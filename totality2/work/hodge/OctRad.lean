/-
  hodge/OctRad.lean — HODGE goal HC-T1c-e2 (onto, lower half): along a ray q = r·d of a lower simplex
  (c = |d₁| + |d₂|, m = c r ≤ 1) the lower chart has modulus f(r) = c r² / (r² + 1 − c r). In cross-multiplied form:
    den_pos    r² + 1 − c r ≥ 1 − c r ≥ 0
    rad_id     c r'²(r² + 1 − c r) − c r²(r'² + 1 − c r') = c (r' − r) (r + r'(1 − c r))
    rad_mono   0 ≤ r ≤ r', c ≥ 0, c r' ≤ 1 ⇒ f(r) ≤ f(r')           (cross-multiplied)
  so f is monotone and bisection on rational r reaches any target modulus.
  Lean 4 core plus hodge/P1OctBox. Proofs by hand.
-/
import hodge.P1OctBox

namespace OctRad
open Open.HodgeF LibRat Open.RQ P1OctBox

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem den_id (c r : Q) : A (A (M r r) ratR.one) (N (M c r)) = A (M r r) (A ratR.one (N (M c r))) := by lib_ring

theorem den_pos (c r : Q) (h : ratPos.nn (A ratR.one (N (M c r)))) :
    ratPos.nn (A (A (M r r) ratR.one) (N (M c r))) := by
  rw [den_id]
  exact ratPos.nn_add _ _ (ratPos.nn_sq _) h

theorem rad_id (c r r' : Q) :
    A (M (M c (M r' r')) (A (A (M r r) ratR.one) (N (M c r))))
      (N (M (M c (M r r)) (A (A (M r' r') ratR.one) (N (M c r')))))
      = M (M c (A r' (N r))) (A r (M r' (A ratR.one (N (M c r))))) := by
  lib_ring

theorem one_cr_id (c r r' : Q) : A ratR.one (N (M c r)) = A (A ratR.one (N (M c r'))) (M c (A r' (N r))) := by lib_ring

/-- **The lower chart modulus is monotone along a ray** (cross-multiplied). -/
theorem rad_mono (c r r' : Q) (hc : ratPos.nn c) (hr : ratPos.nn r) (hrr : ratPos.nn (A r' (N r)))
    (h1 : ratPos.nn (A ratR.one (N (M c r')))) :
    ratPos.nn (A (M (M c (M r' r')) (A (A (M r r) ratR.one) (N (M c r))))
      (N (M (M c (M r r)) (A (A (M r' r') ratR.one) (N (M c r')))))) := by
  rw [rad_id]
  have hr' : ratPos.nn r' := by
    have e : r' = A r (A r' (N r)) := by lib_ring
    rw [e]; exact ratPos.nn_add _ _ hr hrr
  have h1r : ratPos.nn (A ratR.one (N (M c r))) := by
    rw [one_cr_id c r r']
    exact ratPos.nn_add _ _ h1 (ratPos.nn_mul _ _ hc hrr)
  exact ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hc hrr) (ratPos.nn_add _ _ hr (ratPos.nn_mul _ _ hr' h1r))

end OctRad

#print axioms OctRad.den_id
#print axioms OctRad.den_pos
#print axioms OctRad.rad_id
#print axioms OctRad.one_cr_id
#print axioms OctRad.rad_mono
