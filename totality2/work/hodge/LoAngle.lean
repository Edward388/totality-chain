/-
  hodge/LoAngle.lean — HODGE goal HC-T1c-e4f (onto, lower case, the angle): for a point z close to g = (b·u, b)
  (16|z − g|² ≤ e²|z|²) and the lower-chart point p = (fn·conj(d), fd), a defect bound P·|X|² ≤ K (from
  hodge/LoBracket.bracket_scaled or hodge/LoClampS.clamp_scaled, P = 2^k ≥ 1) and a depth with
  P·e²|z|²|p|² ≥ 8|b|²K give AngleLeN z p e (hodge/AngApprox with the wedge identity hodge/LoWedgeG).
    cancel_P    P ≥ 1 and P·x ≥ 0 ⇒ x ≥ 0
    lo_angle    the statement
  Lean 4 core plus hodge/AngApprox, hodge/LoWedgeG. Proofs by hand.
-/
import hodge.AngApprox
import hodge.LoWedgeG

namespace LoAngle
open Open.HodgeF LibRat Open.RQ P1OctBox AngleW AngleWedge AngApprox LoWedge LoWedgeG

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **Cancelling a factor P ≥ 1.** -/
theorem cancel_P (P x : Q) (hP1 : ratPos.nn (A P (N ratR.one))) (h : ratPos.nn (M P x)) : ratPos.nn x := by
  cases rat_total x with
  | inl hx => exact hx
  | inr hn =>
    have hPn : ratPos.nn P := by
      have e : P = A (A P (N ratR.one)) ratR.one := by lib_ring
      rw [e]
      exact ratPos.nn_add _ _ hP1 one_nn
    have hneg : ratPos.nn (ratR.neg (M P x)) := by
      have e : ratR.neg (M P x) = M P (ratR.neg x) := by lib_ring
      rw [e]
      exact ratPos.nn_mul _ _ hPn hn
    have hz : M P x = ratR.zero := rat_antisymm _ h hneg
    have e : x = A (M (A P (N ratR.one)) (ratR.neg x)) (M P x) := by lib_ring
    rw [e, hz]
    have e2 : A (M (A P (N ratR.one)) (ratR.neg x)) ratR.zero = M (A P (N ratR.one)) (ratR.neg x) := by lib_ring
    rw [e2]
    exact ratPos.nn_mul _ _ hP1 hn

/-- **The angle bound in the lower case.** -/
theorem lo_angle (z0 z1 b u d : GQ) (fd fn e P K : Q)
    (h1 : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hP1 : ratPos.nn (A P (N ratR.one)))
    (hX : ratPos.nn (A K (N (M P (xn u d fd fn)))))
    (hk : ratPos.nn (A (M P (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
        (A (A ratR.zero (gnorm2 (M fn d.1, N (M fn d.2)))) (gnorm2 (fd, ratR.zero))))))
      (N (M (M T2 (M T2 T2)) (M (gnorm2 b) K))))) :
    AngleLeN [z0, z1] [(M fn d.1, N (M fn d.2)), (fd, ratR.zero)] e := by
  apply ang_approx z0 z1 (gmul b u) b (M fn d.1, N (M fn d.2)) (fd, ratR.zero) e h1
  rw [wedge_eq b u d fd fn]
  apply cancel_P P _ hP1
  have hb : ratPos.nn (gnorm2 b) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have c8 : ratPos.nn (M T2 (M T2 T2)) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ one_nn one_nn)
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ one_nn one_nn) (ratPos.nn_add _ _ one_nn one_nn))
  have e1 : M P (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
        (A (A ratR.zero (gnorm2 (M fn d.1, N (M fn d.2)))) (gnorm2 (fd, ratR.zero)))))
      (N (M (M T2 (M T2 T2)) (M (gnorm2 b) (xn u d fd fn)))))
      = A (A (M P (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
            (A (A ratR.zero (gnorm2 (M fn d.1, N (M fn d.2)))) (gnorm2 (fd, ratR.zero))))))
          (N (M (M T2 (M T2 T2)) (M (gnorm2 b) K))))
        (M (M T2 (M T2 T2)) (M (gnorm2 b) (A K (N (M P (xn u d fd fn)))))) := by
    generalize gnorm2 b = B
    generalize xn u d fd fn = X
    generalize A (A ratR.zero (gnorm2 z0)) (gnorm2 z1) = Z
    generalize A (A ratR.zero (gnorm2 (M fn d.1, N (M fn d.2)))) (gnorm2 (fd, ratR.zero)) = W
    lib_ring
  rw [e1]
  exact ratPos.nn_add _ _ hk (ratPos.nn_mul _ _ c8 (ratPos.nn_mul _ _ hb hX))

end LoAngle

#print axioms LoAngle.cancel_P
#print axioms LoAngle.lo_angle
