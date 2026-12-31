/-
  T153. found/InfCat — (∞,1)-categories as a point: quasi-categories, i.e.
  simplicial sets (T134) with inner horn fillers; stated here in dimension 2
  for any simplicial set X (the parameter):
    for 1-simplices a, b with  target(a) ≈ source(b)  there is σ ∈ X₂ with
    d₂σ ≈ a and d₀σ ≈ b.
  * Nerves of preorders are quasi-categories in dimension 2 (T134's fill).
  Higher inner horns, ∞-toposes and (∞,n)-categories are the known
  continuation (cited; T196).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Simplicial

namespace Found

namespace InfCat

open Simp

def v0 : DHom 0 1 := ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => Nat.zero_le _⟩
def v1 : DHom 0 1 := ⟨fun _ => 1, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => Nat.le_refl _⟩
def d2 : DHom 1 2 := ⟨fun i => i, fun _ _ => Nat.le_succ _, fun _ h => Nat.le_trans h (Nat.le_succ _)⟩
def d0 : DHom 1 2 := ⟨fun i => i + 1, fun _ _ => Nat.le_succ _, fun _ h => Nat.succ_le_succ h⟩

/-- inner horn Λ²₁ filling for a simplicial set -/
def n0 : Delta.Ob := (0 : Nat)
def n1 : Delta.Ob := (1 : Nat)
def n2 : Delta.Ob := (2 : Nat)

def Inner2 (X : Psh.{0, 0, 0} Delta) : Prop :=
  ∀ a b : (X.obj n1).car, (X.obj n0).eqv (X.map (a := n0) (b := n1) v1 a) (X.map (a := n0) (b := n1) v0 b) →
    ∃ σ : (X.obj n2).car, (X.obj n1).eqv (X.map (a := n1) (b := n2) d2 σ) a ∧
      (X.obj n1).eqv (X.map (a := n1) (b := n2) d0 σ) b

theorem le_one {i : Nat} (h : i ≤ 1) : i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ k => cases k with
    | zero => exact Or.inr rfl
    | succ k => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero k)

/-- nerves of preorders are quasi-categories (dimension 2) -/
theorem nerve_inner2 (Q : Preorder') : Inner2 (nerve Q) := by
  intro a b e
  have e' : a.c 1 = b.c 0 := e 0 (Nat.le_refl 0)
  refine ⟨fill a b e', fun i hi => ?_, fun i hi => ?_⟩
  · rcases le_one hi with h | h <;> (cases h; rfl)
  · rcases le_one hi with h | h <;> cases h
    · exact e'
    · rfl

end InfCat

end Found

#print axioms Found.InfCat.nerve_inner2
#print axioms Found.InfCat.le_one
