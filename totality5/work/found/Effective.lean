/-
  T96. found/Effective — realizability (the logic of the effective topos).

  * Combinatory algebras (A, ·, K, S) with K x y = x, S x y z = x z (y z).
  * Bracket abstraction on expressions with de Bruijn variables:
    (λ e) · x = e[x/0]  (combinatory completeness, by induction).
  * Realizability predicates A → Prop with  φ ⊢ ψ :⟺ ∃ e, ∀ x ∈ φ, e·x ∈ ψ
    form a Heyting (pre)algebra: ∧ by pairing, ∨ by tagged pairs, → by
    application.  Hence every intuitionistic theorem is realized (T65).
  * Condition: over the one-point algebra realizability collapses to
    Ω = (Prop, ↔) (the ordinary topos of sets); the effective topos is the
    case of Kleene's first algebra K1 (its construction needs T81: OPEN).

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: realizability predicates are Prop-valued.
-/
import found.Minimal


universe u

namespace Found

namespace Real

structure CA where
  A : Type u
  app : A → A → A
  k : A
  s : A
  k_ax : ∀ x y, app (app k x) y = x
  s_ax : ∀ x y z, app (app (app s x) y) z = app (app x z) (app y z)

namespace CA
variable (M : CA)

def i : M.A := M.app (M.app M.s M.k) M.k

theorem i_ax (x : M.A) : M.app M.i x = x :=
  (M.s_ax M.k M.k x).trans (M.k_ax x _)

/-! ## Bracket abstraction -/

inductive Ex (M : CA) where
  | var : Nat → Ex M
  | c : M.A → Ex M
  | ap : Ex M → Ex M → Ex M

def cons (x : M.A) (ρ : Nat → M.A) : Nat → M.A
  | 0 => x
  | n + 1 => ρ n

def eval (ρ : Nat → M.A) : Ex M → M.A
  | .var n => ρ n
  | .c a => a
  | .ap e f => M.app (eval ρ e) (eval ρ f)

def lam : Ex M → Ex M
  | .var 0 => .c M.i
  | .var (n + 1) => .ap (.c M.k) (.var n)
  | .c a => .ap (.c M.k) (.c a)
  | .ap e f => .ap (.ap (.c M.s) (lam e)) (lam f)

/-- combinatory completeness -/
theorem lam_beta (ρ : Nat → M.A) (x : M.A) : (e : Ex M) →
    M.app (M.eval ρ (M.lam e)) x = M.eval (M.cons x ρ) e
  | .var 0 => M.i_ax x
  | .var (_ + 1) => M.k_ax _ x
  | .c a => M.k_ax a x
  | .ap e f => (M.s_ax _ _ x).trans
      (congrArg₂' M.app (lam_beta ρ x e) (lam_beta ρ x f))
where
  congrArg₂' {α β γ : Sort _} (g : α → β → γ) {a a' : α} {b b' : β} (h1 : a = a') (h2 : b = b') :
      g a b = g a' b' := by
    cases h1
    cases h2
    rfl

def z0 : Nat → M.A := fun _ => M.k

/-- closed λ-terms -/
def L1 (e : Ex M) : M.A := M.eval M.z0 (M.lam e)
def L2 (e : Ex M) : M.A := M.eval M.z0 (M.lam (M.lam e))
def L3 (e : Ex M) : M.A := M.eval M.z0 (M.lam (M.lam (M.lam e)))

/-- the pair combinator λx y f. f x y -/
def P : M.A := M.L3 (.ap (.ap (.var 0) (.var 2)) (.var 1))

def ki : M.A := M.app M.k M.i

theorem pair_k (x y : M.A) : M.app (M.app (M.app M.P x) y) M.k = x := by
  unfold P L3
  rw [lam_beta, lam_beta, lam_beta]
  exact M.k_ax x y

theorem pair_ki (x y : M.A) : M.app (M.app (M.app M.P x) y) M.ki = y := by
  unfold P L3
  rw [lam_beta, lam_beta, lam_beta]
  show M.app (M.app (M.app M.k M.i) x) y = y
  rw [M.k_ax]
  exact M.i_ax y

end CA

/-! ## The realizability Heyting algebra -/

section RHA
variable (M : CA)

def Pr : Type := M.A → Prop

def rle (φ ψ : M.A → Prop) : Prop := ∃ e, ∀ x, φ x → ψ (M.app e x)

theorem mem_eq {φ : M.A → Prop} {x y : M.A} (h : x = y) (p : φ y) : φ x := h ▸ p

def rmeet (a b : M.A → Prop) : M.A → Prop := fun t => a (M.app t M.k) ∧ b (M.app t M.ki)

def rjoin (a b : M.A → Prop) : M.A → Prop :=
  fun t => (M.app t M.k = M.k ∧ a (M.app t M.ki)) ∨ (M.app t M.k = M.ki ∧ b (M.app t M.ki))

def rimp (a b : M.A → Prop) : M.A → Prop := fun f => ∀ x, a x → b (M.app f x)

def RHA : HA.{u} where
  car := M.A → Prop
  le := rle M
  le_refl _ := ⟨M.i, fun x h => mem_eq M (M.i_ax x) h⟩
  le_trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ =>
    ⟨M.L1 (.ap (.c e₂) (.ap (.c e₁) (.var 0))),
     fun x hx => mem_eq M (M.lam_beta _ x _) (h₂ _ (h₁ x hx))⟩
  top := fun _ => True
  bot := fun _ => False
  meet := rmeet M
  join := rjoin M
  imp := rimp M
  le_top _ := ⟨M.i, fun _ _ => trivial⟩
  bot_le _ := ⟨M.i, fun _ h => h.elim⟩
  meet_l _ _ := ⟨M.L1 (.ap (.var 0) (.c M.k)), fun x h => mem_eq M (M.lam_beta _ x _) h.1⟩
  meet_r _ _ := ⟨M.L1 (.ap (.var 0) (.c M.ki)), fun x h => mem_eq M (M.lam_beta _ x _) h.2⟩
  meet_univ := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ =>
    ⟨M.L1 (.ap (.ap (.c M.P) (.ap (.c e₁) (.var 0))) (.ap (.c e₂) (.var 0))),
     fun x hx => by
      have e : M.app (M.L1 (.ap (.ap (.c M.P) (.ap (.c e₁) (.var 0))) (.ap (.c e₂) (.var 0)))) x =
          M.app (M.app M.P (M.app e₁ x)) (M.app e₂ x) := M.lam_beta _ x _
      rw [e]
      exact ⟨mem_eq M (M.pair_k _ _) (h₁ x hx), mem_eq M (M.pair_ki _ _) (h₂ x hx)⟩⟩
  join_l _ _ := ⟨M.L1 (.ap (.ap (.c M.P) (.c M.k)) (.var 0)), fun x hx => by
      have e : M.app (M.L1 (.ap (.ap (.c M.P) (.c M.k)) (.var 0))) x = M.app (M.app M.P M.k) x :=
        M.lam_beta _ x _
      rw [e]
      exact Or.inl ⟨M.pair_k _ _, mem_eq M (M.pair_ki _ _) hx⟩⟩
  join_r _ _ := ⟨M.L1 (.ap (.ap (.c M.P) (.c M.ki)) (.var 0)), fun x hx => by
      have e : M.app (M.L1 (.ap (.ap (.c M.P) (.c M.ki)) (.var 0))) x = M.app (M.app M.P M.ki) x :=
        M.lam_beta _ x _
      rw [e]
      exact Or.inr ⟨M.pair_k _ _, mem_eq M (M.pair_ki _ _) hx⟩⟩
  join_univ := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ =>
    ⟨M.L1 (.ap (.ap (.ap (.var 0) (.c M.k)) (.ap (.c e₁) (.ap (.var 0) (.c M.ki))))
               (.ap (.c e₂) (.ap (.var 0) (.c M.ki)))),
     fun t ht => by
      have e : M.app (M.L1 (.ap (.ap (.ap (.var 0) (.c M.k)) (.ap (.c e₁) (.ap (.var 0) (.c M.ki))))
               (.ap (.c e₂) (.ap (.var 0) (.c M.ki))))) t =
          M.app (M.app (M.app t M.k) (M.app e₁ (M.app t M.ki))) (M.app e₂ (M.app t M.ki)) :=
        M.lam_beta _ t _
      rw [e]
      cases ht with
      | inl h =>
        rw [h.1, M.k_ax]
        exact h₁ _ h.2
      | inr h =>
        rw [h.1]
        unfold CA.ki
        rw [M.k_ax, M.i_ax]
        exact h₂ _ h.2⟩
  imp_adj := ⟨fun ⟨e, h⟩ =>
      ⟨M.L2 (.ap (.c e) (.ap (.ap (.c M.P) (.var 1)) (.var 0))), fun z hz x hx => by
        have q : M.app (M.app (M.L2 (.ap (.c e) (.ap (.ap (.c M.P) (.var 1)) (.var 0)))) z) x =
            M.app e (M.app (M.app M.P z) x) := by
          unfold CA.L2
          rw [M.lam_beta, M.lam_beta]
          rfl
        rw [q]
        exact h _ ⟨mem_eq M (M.pair_k _ _) hz, mem_eq M (M.pair_ki _ _) hx⟩⟩,
    fun ⟨e, h⟩ =>
      ⟨M.L1 (.ap (.ap (.c e) (.ap (.var 0) (.c M.k))) (.ap (.var 0) (.c M.ki))), fun t ht => by
        have q : M.app (M.L1 (.ap (.ap (.c e) (.ap (.var 0) (.c M.k))) (.ap (.var 0) (.c M.ki)))) t =
            M.app (M.app e (M.app t M.k)) (M.app t M.ki) := M.lam_beta _ t _
        rw [q]
        exact h _ ht.1 _ ht.2⟩⟩

/-- every intuitionistic propositional theorem is uniformly realized -/
theorem realized {φ : Prp.Form} (d : Prp.PD true (fun _ => False) φ) (v : Nat → M.A → Prop) :
    ∃ e, ∀ x : M.A, Prp.interp (RHA M) v (fun _ => False) φ (M.app e x) :=
  match Prp.valid (RHA M) d v (fun _ => False) (fun _ _ => ⟨M.i, fun _ h => h.elim⟩) with
  | ⟨e, h⟩ => ⟨e, fun x => h x trivial⟩

end RHA

/-! ## The one-point algebra: realizability collapses to Ω -/

def unitCA : CA where
  A := Unit
  app _ _ := ()
  k := ()
  s := ()
  k_ax _ _ := rfl
  s_ax _ _ _ := rfl

theorem unit_le_iff (φ ψ : Unit → Prop) : (RHA unitCA).le φ ψ ↔ (φ () → ψ ()) :=
  ⟨fun ⟨_, h⟩ p => h () p, fun h => ⟨(), fun _ p => h p⟩⟩

end Real

end Found

#print axioms Found.Real.CA.i_ax
#print axioms Found.Real.CA.lam_beta
#print axioms Found.Real.CA.pair_k
#print axioms Found.Real.CA.pair_ki
#print axioms Found.Real.RHA
#print axioms Found.Real.realized
#print axioms Found.Real.unit_le_iff
#print axioms Found.Real.mem_eq
