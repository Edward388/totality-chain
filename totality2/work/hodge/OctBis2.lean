/-
  hodge/OctBis2.lean — HODGE goal HC-T1c-e3 (onto, lower half): after bisection the upper end hi of the bracket has
  modulus f(hi) close to the target u (cross-multiplied, fn = c r², fd = r² + 1 − c r of hodge/OctBis):
    close_id   c(hi − lo)(lo + hi) − (fn(hi) − u·fd(hi))·fd(lo)
                 = [c(hi − lo)(lo + hi) − (fn(hi)fd(lo) − fn(lo)fd(hi))] + fd(hi)·(u·fd(lo) − fn(lo))
    hi_close   0 ≤ (fn(hi) − u·fd(hi))·fd(lo) ≤ c (hi − lo)(lo + hi)
    fd_lb      4·fd(r) ≥ 4 − c²   (so fd ≥ 1/2 when c² ≤ 2)
  so f(hi) − u ≤ c (hi − lo)(lo + hi) / (fd(lo) fd(hi)), with hi − lo = 2^{-k}·(initial width).
  Lean 4 core plus hodge/OctBis. Proofs by hand.
-/
import hodge.OctBis

namespace OctBis2
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle OctBis

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

theorem close_id (c u lo hi : Q) :
    A (M (M c (A hi (N lo))) (A lo hi)) (N (M (A (fn c hi) (N (M u (fd c hi)))) (fd c lo)))
      = A (A (M (M c (A hi (N lo))) (A lo hi)) (N (A (M (fn c hi) (fd c lo)) (N (M (fn c lo) (fd c hi))))))
          (M (fd c hi) (A (M u (fd c lo)) (N (fn c lo)))) := by
  generalize M (M c (A hi (N lo))) (A lo hi) = G
  generalize fn c hi = nh
  generalize fn c lo = nl
  generalize fd c hi = dh
  generalize fd c lo = dl
  lib_ring

/-- **The upper end of the bracket is close to the target** (cross-multiplied). -/
theorem hi_close (c u lo hi : Q) (hc : ratPos.nn c) (hlo : ratPos.nn lo) (hw : ratPos.nn (A hi (N lo)))
    (hdh : ratPos.nn (fd c hi)) (hdl : ratPos.nn (fd c lo))
    (hl : ratPos.nn (A (M u (fd c lo)) (N (fn c lo)))) (hh : ratPos.nn (A (fn c hi) (N (M u (fd c hi))))) :
    ratPos.nn (M (A (fn c hi) (N (M u (fd c hi)))) (fd c lo)) ∧
    ratPos.nn (A (M (M c (A hi (N lo))) (A lo hi)) (N (M (A (fn c hi) (N (M u (fd c hi)))) (fd c lo)))) := by
  refine ⟨ratPos.nn_mul _ _ hh hdl, ?_⟩
  rw [close_id]
  exact ratPos.nn_add _ _ (rad_gap c lo hi hc hlo hw) (ratPos.nn_mul _ _ hdh hl)


theorem fd_id (c r : Q) :
    M (M q2 q2) (fd c r) = A (M (A (M q2 r) (N c)) (A (M q2 r) (N c))) (A (M q2 q2) (N (M c c))) := by
  show M (M q2 q2) (A (A (M r r) ratR.one) (N (M c r))) = _
  lib_ring

/-- **The lower-chart denominator is bounded below**: 4·fd(r) ≥ 4 − c². -/
theorem fd_lb (c r : Q) :
    ratPos.nn (A (M (M q2 q2) (fd c r)) (N (A (M q2 q2) (N (M c c))))) := by
  rw [fd_id]
  have e : A (A (M (A (M q2 r) (N c)) (A (M q2 r) (N c))) (A (M q2 q2) (N (M c c)))) (N (A (M q2 q2) (N (M c c))))
      = M (A (M q2 r) (N c)) (A (M q2 r) (N c)) := by
    generalize M (A (M q2 r) (N c)) (A (M q2 r) (N c)) = S
    generalize A (M q2 q2) (N (M c c)) = T
    lib_ring
  rw [e]
  exact ratPos.nn_sq _

end OctBis2

#print axioms OctBis2.close_id
#print axioms OctBis2.hi_close
#print axioms OctBis2.fd_id
#print axioms OctBis2.fd_lb
