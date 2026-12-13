/-
  hodge/LoClampHit.lean — HODGE goal HC-T1c-e4f (the clamped branch of the lower case): when c² ≤ |u|² for
  c = |d₁| + |d₂| (hodge/LoClamp), the equator point p = (c·conj(d), 1) has defect |X|² = |u − c·conj(d)|² ≤ 2ι², so
  with P²ι² ≤ 4|u|² (hodge/LoDir6) P·|X|² ≤ 8|u|² (hodge/LoClampS.clamp_scaled), and hodge/LoAngle.lo_angle
  (fd = 1, fn = c) gives the angle bound once P·e²|z|²|p|² ≥ 8|b|²·8|u|².
    xn_one      xn u d 1 c is the clamp defect
    clamp_hit   the statement
  Lean 4 core plus hodge/LoClamp, hodge/LoClampS, hodge/LoAngle. Proofs by hand.
-/
import hodge.LoClamp
import hodge.LoClampS
import hodge.LoAngle

namespace LoClampHit
open Open.HodgeF LibRat Open.RQ P1OctBox QBle LoWedge AngleW AngleWedge AngApprox LoAngle QAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

theorem xn_one (u d : GQ) (c : Q) :
    xn u d ratR.one c = A (M (A u.1 (N (M c d.1))) (A u.1 (N (M c d.1)))) (M (A u.2 (M c d.2)) (A u.2 (M c d.2))) := by
  show A (M (A (M ratR.one u.1) (N (M c d.1))) (A (M ratR.one u.1) (N (M c d.1))))
      (M (A (M ratR.one u.2) (M c d.2)) (A (M ratR.one u.2) (M c d.2))) = _
  generalize u.1 = a
  generalize u.2 = b
  generalize d.1 = x
  generalize d.2 = y
  lib_ring

/-- **The clamped branch: the equator point gives the angle bound.** -/
theorem clamp_hit (z0 z1 b u d : GQ) (e P : Q) (hd : nd d = ratR.one) (hρ : ratPos.nn (rho u d))
    (hL : ratPos.nn (A (A (absQ u.1) (absQ u.2)) (N (nd u))))
    (hcU : ratPos.nn (A (nd u) (N (M (A (absQ d.1) (absQ d.2)) (A (absQ d.1) (absQ d.2))))))
    (hP : ratPos.nn (A P (N ratR.one)))
    (hι : ratPos.nn (A (M (M q2 q2) (nd u)) (N (M (M P P) (M (iota u d) (iota u d))))))
    (h1 : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M q2 q2) (M q2 q2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hk : ratPos.nn (A (M P (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
        (A (A ratR.zero (gnorm2 (M (A (absQ d.1) (absQ d.2)) d.1, N (M (A (absQ d.1) (absQ d.2)) d.2))))
          (gnorm2 (ratR.one, ratR.zero))))))
      (N (M (M q2 (M q2 q2)) (M (gnorm2 b) (M (M q2 (M q2 q2)) (nd u))))))) :
    AngleLeN [z0, z1] [(M (A (absQ d.1) (absQ d.2)) d.1, N (M (A (absQ d.1) (absQ d.2)) d.2)), (ratR.one, ratR.zero)] e := by
  have hW := LoClamp.clamp u d hd hρ hL hcU
  have hX := LoClampS.clamp_scaled P _ (iota u d) (nd u) hP
    (by
      have e : A (A (M (iota u d) (iota u d)) (M (iota u d) (iota u d)))
          (N (A (M (A u.1 (N (M (A (absQ d.1) (absQ d.2)) d.1))) (A u.1 (N (M (A (absQ d.1) (absQ d.2)) d.1))))
            (M (A u.2 (M (A (absQ d.1) (absQ d.2)) d.2)) (A u.2 (M (A (absQ d.1) (absQ d.2)) d.2)))))
          = A (M q2 (M (iota u d) (iota u d)))
            (N (A (M (A u.1 (N (M (A (absQ d.1) (absQ d.2)) d.1))) (A u.1 (N (M (A (absQ d.1) (absQ d.2)) d.1))))
              (M (A u.2 (M (A (absQ d.1) (absQ d.2)) d.2)) (A u.2 (M (A (absQ d.1) (absQ d.2)) d.2))))) := by
        generalize iota u d = I
        generalize A (M (A u.1 (N (M (A (absQ d.1) (absQ d.2)) d.1))) (A u.1 (N (M (A (absQ d.1) (absQ d.2)) d.1))))
          (M (A u.2 (M (A (absQ d.1) (absQ d.2)) d.2)) (A u.2 (M (A (absQ d.1) (absQ d.2)) d.2))) = W
        lib_ring
      rw [e]
      exact hW) hι
  rw [← xn_one u d (A (absQ d.1) (absQ d.2))] at hX
  exact lo_angle z0 z1 b u d ratR.one (A (absQ d.1) (absQ d.2)) e P (M (M q2 (M q2 q2)) (nd u)) h1 hP hX hk

end LoClampHit

#print axioms LoClampHit.xn_one
#print axioms LoClampHit.clamp_hit
