/-
  hodge/OctOnto5.lean — HODGE goal HC-T1c-e4b (onto, lower half, face coordinates): the lower simplices [0, 1, 5],
  [1, 2, 5], [2, 3, 5], [0, 3, 5] (south pole 5, q = 0 there as at the north pole) have the same q-coordinates as the
  upper ones of hodge/OctOnto1, and the height m = |q₁| + |q₂| is affine on them:
    q1_hit5 … q4_hit5   q(t) = w for the quadrant parameter t of OctOnto1
    m1_eq … m4_eq       m(t) = ±w₁ ± w₂ (the l¹ norm of w in that quadrant)
  Lean 4 core plus hodge/OctOnto1. Proofs by hand.
-/
import hodge.OctOnto1

namespace OctOnto5
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox AngleW OctOnto1

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The first-quadrant point is hit exactly by the lower simplex.** -/
theorem q1_hit5 (w : GQ) : qOf [0, 1, 5] [w.2, A ratR.one (N (A w.1 w.2))] = w := by
  apply pext
  · show A (M w.2 (A ratR.zero (N ratR.one))) (A (M (A ratR.one (N (A w.1 w.2))) (A ratR.zero (N ratR.one))) ratR.one) = w.1
    generalize w.1 = a
    generalize w.2 = b
    lib_ring
  · show A (M w.2 (A ratR.one (N ratR.zero))) (A (M (A ratR.one (N (A w.1 w.2))) (A ratR.zero (N ratR.zero))) ratR.zero) = w.2
    generalize w.1 = a
    generalize w.2 = b
    lib_ring

/-- Second quadrant (w₁ ≤ 0 ≤ w₂): simplex [1, 2, 5], t = (−w₁, 1 + w₁ − w₂). -/
theorem q2_hit5 (w : GQ) : qOf [1, 2, 5] [N w.1, A ratR.one (N (A (N w.1) w.2))] = w := by
  apply pext
  · show A (M (N w.1) (A (N ratR.one) (N ratR.zero)))
        (A (M (A ratR.one (N (A (N w.1) w.2))) (A ratR.zero (N ratR.zero))) ratR.zero) = w.1
    generalize w.1 = a
    generalize w.2 = b
    lib_ring
  · show A (M (N w.1) (A ratR.zero (N ratR.one)))
        (A (M (A ratR.one (N (A (N w.1) w.2))) (A ratR.zero (N ratR.one))) ratR.one) = w.2
    generalize w.1 = a
    generalize w.2 = b
    lib_ring

/-- Third quadrant (w₁, w₂ ≤ 0): simplex [2, 3, 5], t = (−w₂, 1 + w₁ + w₂). -/
theorem q3_hit5 (w : GQ) : qOf [2, 3, 5] [N w.2, A ratR.one (A w.1 w.2)] = w := by
  apply pext
  · show A (M (N w.2) (A ratR.zero (N (N ratR.one))))
        (A (M (A ratR.one (A w.1 w.2)) (A ratR.zero (N (N ratR.one)))) (N ratR.one)) = w.1
    generalize w.1 = a
    generalize w.2 = b
    lib_ring
  · show A (M (N w.2) (A (N ratR.one) (N ratR.zero)))
        (A (M (A ratR.one (A w.1 w.2)) (A ratR.zero (N ratR.zero))) ratR.zero) = w.2
    generalize w.1 = a
    generalize w.2 = b
    lib_ring

/-- Fourth quadrant (w₂ ≤ 0 ≤ w₁): simplex [0, 3, 5], t = (−w₂, 1 − w₁ + w₂). -/
theorem q4_hit5 (w : GQ) : qOf [0, 3, 5] [N w.2, A ratR.one (N (A w.1 (N w.2)))] = w := by
  apply pext
  · show A (M (N w.2) (A ratR.zero (N ratR.one)))
        (A (M (A ratR.one (N (A w.1 (N w.2)))) (A ratR.zero (N ratR.one))) ratR.one) = w.1
    generalize w.1 = a
    generalize w.2 = b
    lib_ring
  · show A (M (N w.2) (A (N ratR.one) (N ratR.zero)))
        (A (M (A ratR.one (N (A w.1 (N w.2)))) (A ratR.zero (N ratR.zero))) ratR.zero) = w.2
    generalize w.1 = a
    generalize w.2 = b
    lib_ring

/-- On the lower simplex [0, 1, 5] the octahedral height is m = w₁ + w₂. -/
theorem m1_eq (w : GQ) : mOf [0, 1, 5] [w.2, A ratR.one (N (A w.1 w.2))] = A w.1 w.2 := by
  show A (M (w.2) (A ratR.one (N ratR.one))) (A (M (A ratR.one (N (A w.1 w.2))) (A ratR.zero (N ratR.one))) ratR.one) = A w.1 w.2
  generalize w.1 = a
  generalize w.2 = b
  lib_ring

/-- On the lower simplex [1, 2, 5] the octahedral height is m = −w₁ + w₂. -/
theorem m2_eq (w : GQ) : mOf [1, 2, 5] [N w.1, A ratR.one (N (A (N w.1) w.2))] = A (N w.1) w.2 := by
  show A (M (N w.1) (A ratR.one (N ratR.one))) (A (M (A ratR.one (N (A (N w.1) w.2))) (A ratR.zero (N ratR.one))) ratR.one) = A (N w.1) w.2
  generalize w.1 = a
  generalize w.2 = b
  lib_ring

/-- On the lower simplex [2, 3, 5] the octahedral height is m = −w₁ − w₂. -/
theorem m3_eq (w : GQ) : mOf [2, 3, 5] [N w.2, A ratR.one (A w.1 w.2)] = N (A w.1 w.2) := by
  show A (M (N w.2) (A ratR.one (N ratR.one))) (A (M (A ratR.one (A w.1 w.2)) (A ratR.zero (N ratR.one))) ratR.one) = N (A w.1 w.2)
  generalize w.1 = a
  generalize w.2 = b
  lib_ring

/-- On the lower simplex [0, 3, 5] the octahedral height is m = w₁ − w₂. -/
theorem m4_eq (w : GQ) : mOf [0, 3, 5] [N w.2, A ratR.one (N (A w.1 (N w.2)))] = A w.1 (N w.2) := by
  show A (M (N w.2) (A ratR.one (N ratR.one))) (A (M (A ratR.one (N (A w.1 (N w.2)))) (A ratR.zero (N ratR.one))) ratR.one) = A w.1 (N w.2)
  generalize w.1 = a
  generalize w.2 = b
  lib_ring

end OctOnto5

#print axioms OctOnto5.q1_hit5
#print axioms OctOnto5.q2_hit5
#print axioms OctOnto5.q3_hit5
#print axioms OctOnto5.q4_hit5
#print axioms OctOnto5.m1_eq
#print axioms OctOnto5.m2_eq
#print axioms OctOnto5.m3_eq
#print axioms OctOnto5.m4_eq
