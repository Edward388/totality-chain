/-
  T109. found/Mostowski — the well-founded side: Mostowski collapse and
  Aczel's tree universe V (the initial algebra; T105 is the final coalgebra).

  * Graph level: on a well-founded (accessible) extensional graph every
    bisimulation is contained in equality — the Mostowski collapse
    n ↦ (set of collapses of children) is injective.  Well-founded graphs
    have no loops.
  * Aczel's V: well-founded trees sup (I, f) with bisimilarity defined by
    recursion (a setoid, no quotient); membership; extensionality holds by
    definition, and ∈-induction (foundation) holds: no x ∈ x, no 2-cycles.
  * Contrast with AFA (T105): there Ω ∈ Ω; here ¬ x ∈ x — initial algebra
    versus final coalgebra of the same powerset functor.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.AFA
import found.Base

namespace Found

namespace WF

/-! ## Graph level -/

section Graph
variable {N : Type} (E : N → N → Prop)

def Child (c n : N) : Prop := E n c

def WellFounded' : Prop := ∀ n, Acc (Child E) n

def Extensional : Prop :=
  ∀ n m, (∀ c, E n c → E m c) → (∀ c, E m c → E n c) → n = m

def GBisim (S : N → N → Prop) : Prop :=
  ∀ a b, S a b → (∀ a', E a a' → ∃ b', E b b' ∧ S a' b') ∧ (∀ b', E b b' → ∃ a', E a a' ∧ S a' b')

/-- Mostowski: on a well-founded extensional graph, bisimilar nodes are equal -/
theorem bisim_eq (hW : WellFounded' E) (hX : Extensional E) {S : N → N → Prop} (hS : GBisim E S) :
    ∀ n m, S n m → n = m := by
  intro n
  induction hW n with
  | intro n _ ih =>
    intro m s
    apply hX n m
    · intro c e
      match (hS n m s).1 c e with
      | ⟨d, e', s'⟩ => exact (ih c e d s') ▸ e'
    · intro d e
      match (hS n m s).2 d e with
      | ⟨c, e', s'⟩ => exact (ih c e' d s').symm ▸ e'

/-- the collapse is injective: equal decorations (in the AFA universe) only for equal nodes -/
theorem collapse_injective (hW : WellFounded' E) (hX : Extensional E) (n m : N)
    (h : AFA.Eqv (AFA.dec ⟨N, E⟩ n) (AFA.dec ⟨N, E⟩ m)) : n = m :=
  match h with
  | ⟨S, hS, s⟩ => bisim_eq E hW hX (S := S) hS n m s

/-- well-founded graphs have no loops -/
theorem no_loop (hW : WellFounded' E) (n : N) : ¬ E n n := by
  induction hW n with
  | intro n _ ih => exact fun e => ih n e e

end Graph

/-! ## Aczel's V: well-founded trees -/

universe uV

inductive V : Type (uV + 1) where
  | sup (I : Type uV) (f : I → V) : V

def V.I : V.{uV} → Type uV
  | .sup I _ => I

def V.f : (x : V.{uV}) → x.I → V.{uV}
  | .sup _ f => f

/-- bisimilarity of trees, by recursion -/
def Eq' : V.{uV} → V.{uV} → Prop
  | .sup _ f, .sup _ g => (∀ i, ∃ j, Eq' (f i) (g j)) ∧ (∀ j, ∃ i, Eq' (f i) (g j))

def Mem (x y : V.{uV}) : Prop := ∃ j, Eq' x (y.f j)

theorem eq_refl : (x : V.{uV}) → Eq' x x
  | .sup _ f => ⟨fun i => ⟨i, eq_refl (f i)⟩, fun j => ⟨j, eq_refl (f j)⟩⟩

theorem eq_symm : (x y : V.{uV}) → Eq' x y → Eq' y x
  | .sup _ _, .sup _ _, ⟨h1, h2⟩ =>
    ⟨fun j => match h2 j with | ⟨i, e⟩ => ⟨i, eq_symm _ _ e⟩,
     fun i => match h1 i with | ⟨j, e⟩ => ⟨j, eq_symm _ _ e⟩⟩

theorem eq_trans : (x y z : V.{uV}) → Eq' x y → Eq' y z → Eq' x z
  | .sup _ _, .sup _ _, .sup _ _, ⟨a1, a2⟩, ⟨b1, b2⟩ =>
    ⟨fun i => match a1 i with
       | ⟨j, e⟩ => match b1 j with
         | ⟨k, e'⟩ => ⟨k, eq_trans _ _ _ e e'⟩,
     fun k => match b2 k with
       | ⟨j, e'⟩ => match a2 j with
         | ⟨i, e⟩ => ⟨i, eq_trans _ _ _ e e'⟩⟩

/-- the trees with bisimilarity: Aczel's setoid model of sets -/
def VS : Found.Setd.{uV + 1} := ⟨V.{uV}, Eq', eq_refl, fun h => eq_symm _ _ h, fun h k => eq_trans _ _ _ h k⟩

theorem mem_resp_right {x y z : V.{uV}} (m : Mem x y) (e : Eq' y z) : Mem x z :=
  match y, z, m, e with
  | .sup _ _, .sup _ _, ⟨j, ex⟩, ⟨e1, _⟩ =>
    match e1 j with
    | ⟨k, e'⟩ => ⟨k, eq_trans _ _ _ ex e'⟩

theorem mem_resp_left {x x' y : V.{uV}} (e : Eq' x x') (m : Mem x y) : Mem x' y :=
  match m with
  | ⟨j, ex⟩ => ⟨j, eq_trans _ _ _ (eq_symm _ _ e) ex⟩

/-- extensionality -/
theorem extensionality (x y : V.{uV}) (h : ∀ z : V.{uV}, Mem z x ↔ Mem z y) : Eq' x y :=
  match x, y with
  | .sup _ f, .sup _ g =>
    ⟨fun i => (h (f i)).mp ⟨i, eq_refl _⟩,
     fun j => match (h (g j)).mpr ⟨j, eq_refl _⟩ with
       | ⟨i, e⟩ => ⟨i, eq_symm _ _ e⟩⟩

/-- ∈-induction (foundation as an induction principle, for respecting predicates) -/
theorem mem_induction (P : V.{uV} → Prop) (hP : ∀ x y, Eq' x y → P x → P y)
    (step : ∀ x : V.{uV}, (∀ y : V.{uV}, Mem y x → P y) → P x) : ∀ x : V.{uV}, P x
  | .sup _ f => step _ (fun _ ⟨i, e⟩ => hP _ _ (eq_symm _ _ e) (mem_induction P hP step (f i)))

/-- foundation: no set is a member of itself -/
theorem not_mem_self : ∀ x : V.{uV}, ¬ Mem x x :=
  mem_induction (fun x => ¬ Mem x x)
    (fun _ _ e h m => h (mem_resp_left (eq_symm _ _ e) (mem_resp_right m (eq_symm _ _ e))))
    (fun x ih m => ih x m m)

/-- the initial/final contrast: V.{uV} has foundation, the AFA universe does not -/
theorem wf_vs_afa : (∀ x : V.{uV}, ¬ Mem x x) ∧ ¬ (∀ x : AFA.HS, ¬ AFA.Mem x x) :=
  ⟨not_mem_self, AFA.not_foundation⟩

end WF

end Found

#print axioms Found.WF.bisim_eq
#print axioms Found.WF.collapse_injective
#print axioms Found.WF.no_loop
#print axioms Found.WF.eq_refl
#print axioms Found.WF.eq_symm
#print axioms Found.WF.eq_trans
#print axioms Found.WF.VS
#print axioms Found.WF.mem_resp_right
#print axioms Found.WF.mem_resp_left
#print axioms Found.WF.extensionality
#print axioms Found.WF.mem_induction
#print axioms Found.WF.not_mem_self
#print axioms Found.WF.wf_vs_afa
