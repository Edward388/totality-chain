/-
  ym/LevTerm — T45C-CL1-G-b: the dimension of a level-j irreducible of SU(2) is controlled by the level k and the
  distance e = |j − k|:
      j + 1 ≤ (k + 1)(e + 1),    (j + 1)² ≤ (k + 1)² (e + 1)²
  so the term (j+1)² h_{jk} of ym/FusionCone2 is at most (k+1)² (e+1)² y^{4e} beyond k: a geometric tail in e
  times (k + 1)².
    le_dist     j ≤ k + |j − k|
    lin_le      j + 1 ≤ (k + 1)(e + 1)
    sq_le       the squared form
  Lean 4 core only, no axioms.
-/
import ym.HeatUpper

namespace LevTerm

open CgSplit

theorem le_dist (j k : Nat) : j ≤ k + dist j k := by
  cases HeatUpper.dist_cases j k with
  | inl h =>
    -- j + d = k
    have : j ≤ k := by rw [← h]; exact Nat.le_add_right j _
    exact Nat.le_trans this (Nat.le_add_right k _)
  | inr h => rw [h]; exact Nat.le_refl j

theorem lin_le (j k : Nat) : j + 1 ≤ (k + 1) * (dist j k + 1) := by
  have h := Nat.succ_le_succ (le_dist j k)
  have e : (k + 1) * (dist j k + 1) = k + dist j k + 1 + k * dist j k := by lib_nat
  rw [e]
  exact Nat.le_trans h (Nat.le_add_right _ _)

theorem sq_le (j k : Nat) :
    (j + 1) * (j + 1) ≤ ((k + 1) * (k + 1)) * ((dist j k + 1) * (dist j k + 1)) := by
  have h := Nat.mul_le_mul (lin_le j k) (lin_le j k)
  have e : (k + 1) * (dist j k + 1) * ((k + 1) * (dist j k + 1)) =
      ((k + 1) * (k + 1)) * ((dist j k + 1) * (dist j k + 1)) := by lib_nat
  rw [e] at h; exact h

end LevTerm

#print axioms LevTerm.le_dist
#print axioms LevTerm.lin_le
#print axioms LevTerm.sq_le
