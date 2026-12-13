/-
  hodge/LoCase.lean — HODGE goal HC-T1c-e4f (the lower case, assembled up to the defect bound): suppose a family of
  lower-chart points p_k = (fn_k·conj(d_k), fd_k) has defect bounds 2^k·|X_k|² ≤ K with one constant K (from
  hodge/LoBracket.bracket_scaled or hodge/LoClampS.clamp_scaled) and |p_k|² ≥ c₀. If z is close to g = (b·u, b)
  and E = e²|z|²c₀ > 0, then some p_k satisfies AngleLeN z p_k e (hodge/LoPick picks k, hodge/LoAngle concludes).
    lo_case     the statement
  Lean 4 core plus hodge/LoAngle, hodge/LoPick. Proofs by hand.
-/
import hodge.LoAngle
import hodge.LoPick

namespace LoCase
open Open.HodgeF LibRat Open.RQ P1OctBox AngleW AngleWedge AngApprox LoWedge LoAngle

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **Some depth of the lower case gives the angle bound.** -/
theorem lo_case (z0 z1 b u : GQ) (d : Nat → GQ) (fd fn : Nat → Q) (e K c0 : Q)
    (h1 : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hX : ∀ k, ratPos.nn (A K (N (M (Bisect.pw k) (xn u (d k) (fd k) (fn k))))))
    (hp : ∀ k, ratPos.nn (A (A (A ratR.zero (gnorm2 (M (fn k) (d k).1, N (M (fn k) (d k).2)))) (gnorm2 (fd k, ratR.zero)))
      (N c0)))
    (hE : ratPos.nn (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) c0)))
    (hE0 : M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) c0) ≠ zeroQ) :
    ∃ k, AngleLeN [z0, z1] [(M (fn k) (d k).1, N (M (fn k) (d k).2)), (fd k, ratR.zero)] e := by
  obtain ⟨k, hP1, hk⟩ := LoPick.lo_pick (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) c0))
    (M (M T2 (M T2 T2)) (M (gnorm2 b) K)) hE hE0
  refine ⟨k, lo_angle z0 z1 b u (d k) (fd k) (fn k) e (Bisect.pw k) K h1 hP1 (hX k) ?_⟩
  have hPn : ratPos.nn (Bisect.pw k) := by
    have e1 : Bisect.pw k = A (A (Bisect.pw k) (N ratR.one)) ratR.one := by
      generalize Bisect.pw k = P
      lib_ring
    rw [e1]
    exact ratPos.nn_add _ _ hP1 P1OctBox.one_nn
  have hZ : ratPos.nn (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ ratPos.nn_zero (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
  have hrest := ratPos.nn_mul _ _ hPn (ratPos.nn_mul _ _ (ratPos.nn_sq e) (ratPos.nn_mul _ _ hZ (hp k)))
  have e2 : A (M (Bisect.pw k) (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
        (A (A ratR.zero (gnorm2 (M (fn k) (d k).1, N (M (fn k) (d k).2)))) (gnorm2 (fd k, ratR.zero))))))
      (N (M (M T2 (M T2 T2)) (M (gnorm2 b) K)))
      = A (A (M (Bisect.pw k) (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) c0)))
          (N (M (M T2 (M T2 T2)) (M (gnorm2 b) K))))
        (M (Bisect.pw k) (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
          (A (A (A ratR.zero (gnorm2 (M (fn k) (d k).1, N (M (fn k) (d k).2)))) (gnorm2 (fd k, ratR.zero))) (N c0))))) := by
    generalize Bisect.pw k = P
    generalize A (A ratR.zero (gnorm2 z0)) (gnorm2 z1) = Z
    generalize A (A ratR.zero (gnorm2 (M (fn k) (d k).1, N (M (fn k) (d k).2)))) (gnorm2 (fd k, ratR.zero)) = W
    generalize gnorm2 b = B
    lib_ring
  rw [e2]
  exact ratPos.nn_add _ _ hk hrest

end LoCase

#print axioms LoCase.lo_case
