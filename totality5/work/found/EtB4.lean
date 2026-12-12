/-
  T209 (Lawvere–Mitchell), direction B, part 4. found/EtB4 — the internal
  language read on environments of points: an environment of a context is a
  list of points; terms evaluate to points and formulas to propositions by
  plain recursion (so concrete predicates unfold definitionally). The
  reading agrees with the arrow semantics at the tuple of the environment,
  hence every formula is internal on environments, and comprehension
  gives, for every formula and environment, the point of P A of its
  instances.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB3

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

def Env : List E.Obj → Type
  | [] => Unit
  | A :: Γ => E.Hom E.one A × Env Γ

def tup : {Γ : List E.Obj} → Env E Γ → E.Hom E.one (ctx E Γ)
  | [], _ => E.id E.one
  | _ :: _, ρ => E.pair (tup ρ.2) ρ.1

def get : {Γ : List E.Obj} → {A : E.Obj} → Ix E Γ A → Env E Γ → E.Hom E.one A
  | _ :: _, _, .z, ρ => ρ.1
  | _ :: _, _, .s i, ρ => get i ρ.2

def eval {Γ : List E.Obj} : {A : E.Obj} → Tm E Γ A → Env E Γ → E.Hom E.one A
  | _, .var i, ρ => get E i ρ
  | _, .ap f t, ρ => E.comp f (eval t ρ)
  | _, .pr t u, ρ => E.pair (eval t ρ) (eval u ρ)
  | _, .cst a, _ => a

def semE : {Γ : List E.Obj} → Fm E Γ → Env E Γ → Prop
  | _, .eq t u, ρ => eval E t ρ = eval E u ρ
  | _, .tr t, ρ => eval E t ρ = E.tru
  | _, .bot, _ => False
  | _, .and φ ψ, ρ => semE φ ρ ∧ semE ψ ρ
  | _, .or φ ψ, ρ => semE φ ρ ∨ semE ψ ρ
  | _, .imp φ ψ, ρ => semE φ ρ → semE ψ ρ
  | _, .all A φ, ρ => ∀ a : E.Hom E.one A, semE φ (a, ρ)
  | _, .ex A φ, ρ => ∃ a : E.Hom E.one A, semE φ (a, ρ)

theorem get_tup : {Γ : List E.Obj} → {A : E.Obj} → (i : Ix E Γ A) → (ρ : Env E Γ) →
    E.comp (vden E i) (tup E ρ) = get E i ρ
  | _ :: _, _, .z, ρ => E.p2_pair _ _
  | _ :: _, _, .s i, ρ => by
      show E.comp (E.comp (vden E i) E.p1) (E.pair (tup E ρ.2) ρ.1) = get E i ρ.2
      rw [← E.assoc, E.p1_pair]
      exact get_tup i ρ.2

theorem eval_tup {Γ : List E.Obj} : {A : E.Obj} → (t : Tm E Γ A) → (ρ : Env E Γ) →
    E.comp (den E t) (tup E ρ) = eval E t ρ
  | _, .var i, ρ => get_tup E i ρ
  | _, .ap f t, ρ => by
      show E.comp (E.comp f (den E t)) (tup E ρ) = E.comp f (eval E t ρ)
      rw [← E.assoc, eval_tup t ρ]
  | _, .pr t u, ρ => by
      show E.comp (E.pair (den E t) (den E u)) (tup E ρ) = E.pair (eval E t ρ) (eval E u ρ)
      rw [pair_comp, eval_tup t ρ, eval_tup u ρ]
  | _, .cst a, ρ => const_pt E a _

theorem semE_tup : {Γ : List E.Obj} → (φ : Fm E Γ) → (ρ : Env E Γ) → (semE E φ ρ ↔ sem E φ (tup E ρ))
  | _, .eq t u, ρ => by
      show eval E t ρ = eval E u ρ ↔ E.comp (den E t) (tup E ρ) = E.comp (den E u) (tup E ρ)
      rw [eval_tup, eval_tup]
  | _, .tr t, ρ => by
      show eval E t ρ = E.tru ↔ E.comp (den E t) (tup E ρ) = E.tru
      rw [eval_tup]
  | _, .bot, _ => Iff.rfl
  | _, .and φ ψ, ρ => ⟨fun ⟨a, b⟩ => ⟨(semE_tup φ ρ).1 a, (semE_tup ψ ρ).1 b⟩,
      fun ⟨a, b⟩ => ⟨(semE_tup φ ρ).2 a, (semE_tup ψ ρ).2 b⟩⟩
  | _, .or φ ψ, ρ => ⟨fun h => h.elim (fun a => .inl ((semE_tup φ ρ).1 a)) (fun b => .inr ((semE_tup ψ ρ).1 b)),
      fun h => h.elim (fun a => .inl ((semE_tup φ ρ).2 a)) (fun b => .inr ((semE_tup ψ ρ).2 b))⟩
  | _, .imp φ ψ, ρ => ⟨fun h a => (semE_tup ψ ρ).1 (h ((semE_tup φ ρ).2 a)),
      fun h a => (semE_tup ψ ρ).2 (h ((semE_tup φ ρ).1 a))⟩
  | _, .all _ φ, ρ => ⟨fun h a => (semE_tup φ (a, ρ)).1 (h a), fun h a => (semE_tup φ (a, ρ)).2 (h a)⟩
  | _, .ex _ φ, ρ => ⟨fun ⟨a, h⟩ => ⟨a, (semE_tup φ (a, ρ)).1 h⟩, fun ⟨a, h⟩ => ⟨a, (semE_tup φ (a, ρ)).2 h⟩⟩

/-- internal predicates of environments -/
def IntE {Γ : List E.Obj} (Q : Env E Γ → Prop) : Prop :=
  ∃ χ : E.Hom (ctx E Γ) E.Ω, ∀ ρ, Q ρ ↔ E.comp χ (tup E ρ) = E.tru

theorem int_semE (K : CP.Classical') {Γ : List E.Obj} (φ : Fm E Γ) : IntE E (semE E φ) :=
  match int_sem E K φ with
  | ⟨χ, e⟩ => ⟨χ, fun ρ => (semE_tup E φ ρ).trans (e _)⟩

/-- comprehension for a formula in an environment -/
theorem comprE (K : CP.Classical') {Γ : List E.Obj} {A : E.Obj} (φ : Fm E (A :: Γ)) (ρ : Env E Γ) :
    ∃ s : E.Hom E.one (P E A), ∀ a, Mem E a s ↔ semE E φ (a, ρ) :=
  match compr E (int_sem E K φ) with
  | ⟨f, hf⟩ => ⟨E.comp f (tup E ρ), fun a => (hf (tup E ρ) a).trans (semE_tup E φ (a, ρ)).symm⟩

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.get_tup
#print axioms Found.ETB.ETCS.eval_tup
#print axioms Found.ETB.ETCS.semE_tup
#print axioms Found.ETB.ETCS.int_semE
#print axioms Found.ETB.ETCS.comprE
