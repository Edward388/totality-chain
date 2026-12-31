/-
  Shared tool R3 (inner set theory), part 1. found/IZ1 — reasoning inside an
  arbitrary model of ZF (found/NbgZ5 ZF(B0)) by definable predicates:
  * a model: a structure (D, ∈) in which every axiom of ZF(B0) holds;
  * a predicate on valuations is definable when some L0 formula has exactly
    its truth values; definable predicates are closed under ∈-atoms, the
    connectives, both quantifiers and renaming of variables — so the schemes
    of ZF can be used for predicates built from these, without writing
    formulas by hand;
  * the axioms read semantically: extensionality (Leibniz), invariance of
    definable predicates under coextension, separation (from replacement),
    replacement, foundation (∈-minimal elements), pairing, union, power
    set, infinity.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NbgZ7

namespace Found

namespace IZ

open FO FOCT NBGc

structure ZM where
  D : Type
  R : Nat → List D → Prop
  zf : ∀ φ, ZF B0 φ → ∀ v : Nat → D, Sat R φ v
  d0 : D

variable (M : ZM)

abbrev In (x y : M.D) : Prop := mem M.R x y

/-- a definable predicate of valuations -/
def Def (P : (Nat → M.D) → Prop) : Prop := ∃ φ, L0 φ ∧ ∀ v, Sat M.R φ v ↔ P v

theorem def_mem (i j : Nat) : Def M (fun v => In M (v i) (v j)) := ⟨m i j, l0_m i j, fun _ => Iff.rfl⟩

theorem def_congr {P Q : (Nat → M.D) → Prop} (h : ∀ v, P v ↔ Q v) (hP : Def M P) : Def M Q :=
  match hP with
  | ⟨φ, hl, e⟩ => ⟨φ, hl, fun v => (e v).trans (h v)⟩

theorem def_and {P Q : (Nat → M.D) → Prop} (hP : Def M P) (hQ : Def M Q) : Def M (fun v => P v ∧ Q v) :=
  match hP, hQ with
  | ⟨φ, l1, e1⟩, ⟨ψ, l2, e2⟩ => ⟨.conj φ ψ, ⟨l1, l2⟩, fun v =>
    ⟨fun ⟨a, b⟩ => ⟨(e1 v).1 a, (e2 v).1 b⟩, fun ⟨a, b⟩ => ⟨(e1 v).2 a, (e2 v).2 b⟩⟩⟩

theorem def_or {P Q : (Nat → M.D) → Prop} (hP : Def M P) (hQ : Def M Q) : Def M (fun v => P v ∨ Q v) :=
  match hP, hQ with
  | ⟨φ, l1, e1⟩, ⟨ψ, l2, e2⟩ => ⟨.disj φ ψ, ⟨l1, l2⟩, fun v =>
    ⟨fun h => h.elim (fun a => .inl ((e1 v).1 a)) (fun b => .inr ((e2 v).1 b)),
     fun h => h.elim (fun a => .inl ((e1 v).2 a)) (fun b => .inr ((e2 v).2 b))⟩⟩

theorem def_imp {P Q : (Nat → M.D) → Prop} (hP : Def M P) (hQ : Def M Q) : Def M (fun v => P v → Q v) :=
  match hP, hQ with
  | ⟨φ, l1, e1⟩, ⟨ψ, l2, e2⟩ => ⟨.imp φ ψ, ⟨l1, l2⟩, fun v =>
    ⟨fun h a => (e2 v).1 (h ((e1 v).2 a)), fun h a => (e2 v).2 (h ((e1 v).1 a))⟩⟩

theorem def_false : Def M (fun _ => False) := ⟨.bot, trivial, fun _ => Iff.rfl⟩

theorem def_true : Def M (fun _ => True) :=
  ⟨.imp .bot .bot, ⟨trivial, trivial⟩, fun _ => ⟨fun _ => trivial, fun _ h => h⟩⟩

theorem def_not {P : (Nat → M.D) → Prop} (hP : Def M P) : Def M (fun v => ¬ P v) := def_imp M hP (def_false M)

theorem def_iff {P Q : (Nat → M.D) → Prop} (hP : Def M P) (hQ : Def M Q) : Def M (fun v => P v ↔ Q v) :=
  def_congr M (fun _ => ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.1, h.2⟩⟩) (def_and M (def_imp M hP hQ) (def_imp M hQ hP))

theorem def_all {P : (Nat → M.D) → Prop} (hP : Def M P) : Def M (fun v => ∀ d, P (ext v d)) :=
  match hP with
  | ⟨φ, l, e⟩ => ⟨.all φ, l, fun v => ⟨fun h d => (e (ext v d)).1 (h d), fun h d => (e (ext v d)).2 (h d)⟩⟩

theorem def_ex {P : (Nat → M.D) → Prop} (hP : Def M P) : Def M (fun v => ∃ d, P (ext v d)) :=
  match hP with
  | ⟨φ, l, e⟩ => ⟨.ex φ, l, fun v => ⟨fun ⟨d, h⟩ => ⟨d, (e (ext v d)).1 h⟩, fun ⟨d, h⟩ => ⟨d, (e (ext v d)).2 h⟩⟩⟩

theorem def_ren (σ : Nat → Nat) {P : (Nat → M.D) → Prop} (hP : Def M P) : Def M (fun v => P (fun n => v (σ n))) :=
  match hP with
  | ⟨φ, l, e⟩ => ⟨ren σ φ, l0_ren σ φ l, fun v => (sat_ren M.R φ σ v).trans (e _)⟩

/-- coextension is definable -/
theorem def_ceq (i j : Nat) : Def M (fun v => Ceq M.R (v i) (v j)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_iff M (def_mem M 0 (i + 1)) (def_mem M 0 (j + 1))))

/-! ## the axioms, semantically -/

theorem extD : ExtD M.R := extAx_D M.R (M.zf extAx (.inl rfl) (fun _ => M.d0))

/-- definable predicates respect coextension -/
theorem def_resp {P : (Nat → M.D) → Prop} (hP : Def M P) {v w : Nat → M.D} (h : ∀ n, Ceq M.R (v n) (w n))
    (hv : P v) : P w :=
  match hP with
  | ⟨φ, l, e⟩ => (e w).1 (sat_ceq M.R (extD M) φ l h ((e v).2 hv))

theorem ceq_ext0 (v : Nat → M.D) {x y : M.D} (h : Ceq M.R x y) : ∀ n, Ceq M.R (ext v x n) (ext v y n)
  | 0 => h
  | _ + 1 => ceq_refl M.R _

/-- replacement: Θ(w, z) with w = variable 0, z = variable 1 -/
theorem repl {Θ : (Nat → M.D) → Prop} (hΘ : Def M Θ) (v : Nat → M.D) (a : M.D)
    (fn : ∀ w, In M w a → ∀ z z', Θ (ext (ext v z) w) → Θ (ext (ext v z') w) → Ceq M.R z z') :
    ∃ b, ∀ z, In M z b ↔ ∃ w, In M w a ∧ Θ (ext (ext v z) w) :=
  match hΘ with
  | ⟨θ, l, e⟩ =>
    match replZ_use M.R θ v (M.zf _ (.inr (.inr (.inl ⟨θ, l, rfl⟩))) v) a
        (fun w hw z z' h1 h2 => fn w hw z z' ((e _).1 h1) ((e _).1 h2)) with
    | ⟨b, hb⟩ => ⟨b, fun z => (hb z).trans ⟨fun ⟨w, h1, h2⟩ => ⟨w, h1, (e _).1 h2⟩, fun ⟨w, h1, h2⟩ => ⟨w, h1, (e _).2 h2⟩⟩⟩

/-- foundation: variable 0 is the element -/
theorem found {P : (Nat → M.D) → Prop} (hP : Def M P) (v : Nat → M.D) (hx : ∃ x, P (ext v x)) :
    ∃ x, P (ext v x) ∧ ∀ y, In M y x → ¬ P (ext v y) :=
  match hP with
  | ⟨θ, l, e⟩ =>
    match foundZ_use M.R θ v (M.zf _ (.inr (.inr (.inr ⟨θ, l, rfl⟩))) v)
        (match hx with | ⟨x, h⟩ => ⟨x, (e _).2 h⟩) with
    | ⟨x, h1, h2⟩ => ⟨x, (e _).1 h1, fun y hy hP' => h2 y hy ((e _).2 hP')⟩

/-- shifting a predicate by two places for the replacement layout -/
def sh2 (P : (Nat → M.D) → Prop) : (Nat → M.D) → Prop := fun u => P (ext (fun n => u (n + 2)) (u 0))

def σs : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

theorem def_sh2 {P : (Nat → M.D) → Prop} (hP : Def M P) : Def M (sh2 M P) :=
  def_congr M (fun u => by
    show P (fun n => u (σs n)) ↔ P (ext (fun n => u (n + 2)) (u 0))
    exact ⟨fun h => def_resp M hP (v := fun n => u (σs n)) (w := ext (fun n => u (n + 2)) (u 0))
        (fun n => match n with
        | 0 => ceq_refl M.R _
        | _ + 1 => ceq_refl M.R _) h,
      fun h => def_resp M hP (v := ext (fun n => u (n + 2)) (u 0)) (w := fun n => u (σs n))
        (fun n => match n with
        | 0 => ceq_refl M.R _
        | _ + 1 => ceq_refl M.R _) h⟩) (def_ren M σs hP)

/-- separation: variable 0 is the element -/
theorem sep {P : (Nat → M.D) → Prop} (hP : Def M P) (v : Nat → M.D) (a : M.D) :
    ∃ b, ∀ x, In M x b ↔ In M x a ∧ P (ext v x) :=
  let Θ : (Nat → M.D) → Prop := fun u => sh2 M P u ∧ Ceq M.R (u 1) (u 0)
  have hΘ : Def M Θ := def_and M (def_sh2 M hP) (def_ceq M 1 0)
  match repl M hΘ v a (fun _ _ _ _ h1 h2 => ceq_trans M.R h1.2 (ceq_symm M.R h2.2)) with
  | ⟨b, hb⟩ => ⟨b, fun x =>
    ⟨fun h => match (hb x).1 h with
      | ⟨_, hw, hP', hc⟩ => ⟨mem_resp M.R (extD M) (ceq_symm M.R hc) (ceq_refl M.R a) hw,
          def_resp M hP (ceq_ext0 M v (ceq_symm M.R hc)) hP'⟩,
     fun ⟨h1, h2⟩ => (hb x).2 ⟨x, h1, h2, ceq_refl M.R x⟩⟩⟩

/-! ## the set axioms -/

theorem pairing : Pairing M.R := pairing_of M.R (M.zf pairAx (.inr (.inl (.inl rfl))) (fun _ => M.d0))

theorem union_ex (a : M.D) : ∃ c, ∀ u, In M u c ↔ ∃ t, In M t a ∧ In M u t :=
  match M.zf unionAx (.inr (.inl (.inr (.inl rfl)))) (fun _ => M.d0) a with
  | ⟨c, hc⟩ => ⟨c, fun u => ⟨(hc u).1, (hc u).2⟩⟩

theorem power_ex (a : M.D) : ∃ c, ∀ u, In M u c ↔ ∀ t, In M t u → In M t a :=
  match M.zf powerAx (.inr (.inl (.inr (.inr (.inl rfl))))) (fun _ => M.d0) a with
  | ⟨c, hc⟩ => ⟨c, fun u => ⟨(hc u).1, (hc u).2⟩⟩

theorem inf_ex : ∃ c, (∃ e, In M e c ∧ ∀ s, ¬ In M s e) ∧
    ∀ x, In M x c → ∃ y, In M y c ∧ ∀ s, In M s y ↔ (In M s x ∨ Ceq M.R s x) :=
  match M.zf infAx (.inr (.inl (.inr (.inr (.inr rfl))))) (fun _ => M.d0) with
  | ⟨c, ⟨e, he, hne⟩, hs⟩ => ⟨c, ⟨e, he, fun s hs' => hne s hs'⟩, fun x hx => match hs x hx with
    | ⟨y, hy, hyy⟩ => ⟨y, hy, fun s => ⟨fun h => ((hyy s).1 h).elim .inl (fun e => .inr (c2 M.R e)),
        fun h => (hyy s).2 (h.elim .inl (fun e => .inr (c1 M.R e)))⟩⟩⟩

end IZ

end Found

#print axioms Found.IZ.def_all
#print axioms Found.IZ.def_ren
#print axioms Found.IZ.def_ceq
#print axioms Found.IZ.extD
#print axioms Found.IZ.def_resp
#print axioms Found.IZ.repl
#print axioms Found.IZ.found
#print axioms Found.IZ.sep
#print axioms Found.IZ.pairing
#print axioms Found.IZ.union_ex
#print axioms Found.IZ.power_ex
#print axioms Found.IZ.inf_ex
#print axioms Found.IZ.def_mem
#print axioms Found.IZ.def_congr
#print axioms Found.IZ.def_and
#print axioms Found.IZ.def_or
#print axioms Found.IZ.def_imp
#print axioms Found.IZ.def_false
#print axioms Found.IZ.def_true
#print axioms Found.IZ.def_not
#print axioms Found.IZ.def_iff
#print axioms Found.IZ.def_ex
#print axioms Found.IZ.ceq_ext0
#print axioms Found.IZ.def_sh2
