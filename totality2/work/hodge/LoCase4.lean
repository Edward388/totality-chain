/-
  hodge/LoCase4.lean — HODGE goal HC-T1c-e4f (the lower case with the bound of hodge/LoPNorm): as hodge/LoCase, but
  with the uniform bound 4|p_k|² ≥ 1 of hodge/LoPNorm.p_norm in place of |p_k|² ≥ c₀; the depth is picked with
  2^k e²|z|² ≥ 32|b|²K and the factor 4 is cancelled by hodge/LoPNorm.half_nn.
    lo_case4    the statement
  Lean 4 core plus hodge/LoAngle, hodge/LoPick, hodge/LoPNorm. Proofs by hand.
-/
import hodge.LoAngle
import hodge.LoPick
import hodge.LoPNorm

namespace LoCase4
open Open.HodgeF LibRat Open.RQ P1OctBox AngleW AngleWedge AngApprox LoWedge LoAngle LoPNorm

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **Some depth of the lower case gives the angle bound** (uniform bound 4|p|² ≥ 1). -/
theorem lo_case4 (z0 z1 b u : GQ) (d : Nat → GQ) (fd fn : Nat → Q) (e K : Q)
    (h1 : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hX : ∀ k, ratPos.nn (A K (N (M (Bisect.pw k) (xn u (d k) (fd k) (fn k))))))
    (hp : ∀ k, ratPos.nn (A (M (M T2 T2)
      (A (A ratR.zero (gnorm2 (M (fn k) (d k).1, N (M (fn k) (d k).2)))) (gnorm2 (fd k, ratR.zero)))) (N ratR.one)))
    (hE : ratPos.nn (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
    (hE0 : M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) ≠ zeroQ) :
    ∃ k, AngleLeN [z0, z1] [(M (fn k) (d k).1, N (M (fn k) (d k).2)), (fd k, ratR.zero)] e := by
  obtain ⟨k, hP1, hk⟩ := LoPick.lo_pick (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
    (M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b) K))) hE hE0
  refine ⟨k, lo_angle z0 z1 b u (d k) (fd k) (fn k) e (Bisect.pw k) K h1 hP1 (hX k) ?_⟩
  have hPn : ratPos.nn (Bisect.pw k) := by
    have e1 : Bisect.pw k = A (A (Bisect.pw k) (N ratR.one)) ratR.one := by
      generalize Bisect.pw k = P
      lib_ring
    rw [e1]
    exact ratPos.nn_add _ _ hP1 P1OctBox.one_nn
  have hrest := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hPn hE) (hp k)
  apply half_nn
  apply half_nn
  have e2 : M T2 (M T2 (A (M (Bisect.pw k) (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
        (A (A ratR.zero (gnorm2 (M (fn k) (d k).1, N (M (fn k) (d k).2)))) (gnorm2 (fd k, ratR.zero))))))
      (N (M (M T2 (M T2 T2)) (M (gnorm2 b) K)))))
      = A (A (M (Bisect.pw k) (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
          (N (M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b) K)))))
        (M (M (Bisect.pw k) (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
          (A (M (M T2 T2) (A (A ratR.zero (gnorm2 (M (fn k) (d k).1, N (M (fn k) (d k).2)))) (gnorm2 (fd k, ratR.zero))))
            (N ratR.one))) := by
    generalize Bisect.pw k = P
    generalize A (A ratR.zero (gnorm2 z0)) (gnorm2 z1) = Z
    generalize A (A ratR.zero (gnorm2 (M (fn k) (d k).1, N (M (fn k) (d k).2)))) (gnorm2 (fd k, ratR.zero)) = W
    generalize gnorm2 b = B
    lib_ring
  rw [e2]
  exact ratPos.nn_add _ _ hk hrest

end LoCase4

#print axioms LoCase4.lo_case4
