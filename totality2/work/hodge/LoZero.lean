/-
  hodge/LoZero.lean — HODGE goal HC-T1c-e5 (the lower case with u = 0): when |u|² = 0 the lower-chart point
  (0, 1) already satisfies the angle bound (hodge/LoAngle.lo_angle with fd = 1, fn = 0, P = 1, K = 0), for any
  direction d; this is the branch the bisection cannot start on (its test at r = 0 needs |u|² > 0).
    lo_zero   the statement
  Lean 4 core plus hodge/LoAngle. Proofs by hand.
-/
import hodge.LoAngle

namespace LoZero
open Open.HodgeF LibRat Open.RQ P1OctBox AngleW AngleWedge AngApprox LoWedge LoWedgeG LoAngle

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **The lower case with u = 0.** -/
theorem lo_zero (z0 z1 b u d : GQ) (e : Q)
    (h1 : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hE : ratPos.nn (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
    (hU0 : A (M u.1 u.1) (M u.2 u.2) = ratR.zero) :
    AngleLeN [z0, z1] [(M ratR.zero d.1, N (M ratR.zero d.2)), (ratR.one, ratR.zero)] e := by
  have hP1 : ratPos.nn (A ratR.one (N ratR.one)) := by
    have e0 : A ratR.one (N ratR.one) = ratR.zero := by lib_ring
    rw [e0]
    exact ratPos.nn_zero
  have hxn : xn u d ratR.one ratR.zero = ratR.zero := by
    have e1 : xn u d ratR.one ratR.zero = A (M u.1 u.1) (M u.2 u.2) := by
      unfold xn
      lib_ring
    rw [e1, hU0]
  have hX : ratPos.nn (A ratR.zero (N (M ratR.one (xn u d ratR.one ratR.zero)))) := by
    rw [hxn]
    have e2 : A ratR.zero (N (M ratR.one ratR.zero)) = ratR.zero := by lib_ring
    rw [e2]
    exact ratPos.nn_zero
  have g1 : gnorm2 (ratR.one, ratR.zero) = ratR.one := by
    show A (M ratR.one ratR.one) (M ratR.zero ratR.zero) = ratR.one
    lib_ring
  have g0 : gnorm2 (M ratR.zero d.1, N (M ratR.zero d.2)) = ratR.zero := by
    show A (M (M ratR.zero d.1) (M ratR.zero d.1)) (M (N (M ratR.zero d.2)) (N (M ratR.zero d.2))) = ratR.zero
    lib_ring
  have hk : ratPos.nn (A (M ratR.one (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
      (A (A ratR.zero (gnorm2 (M ratR.zero d.1, N (M ratR.zero d.2)))) (gnorm2 (ratR.one, ratR.zero))))))
      (N (M (M T2 (M T2 T2)) (M (gnorm2 b) ratR.zero)))) := by
    rw [g0, g1]
    generalize A (A ratR.zero (gnorm2 z0)) (gnorm2 z1) = Z at hE ⊢
    generalize gnorm2 b = B
    have e3 : A (M ratR.one (M (M e e) (M Z (A (A ratR.zero ratR.zero) ratR.one))))
        (N (M (M T2 (M T2 T2)) (M B ratR.zero))) = M (M e e) Z := by lib_ring
    rw [e3]
    exact hE
  exact lo_angle z0 z1 b u d ratR.one ratR.zero e ratR.one ratR.zero h1 hP1 hX hk

end LoZero

#print axioms LoZero.lo_zero
