/-
  hodge/LoRForm.lean — HODGE goal HC-T1c-e5 (onto, lower case: one form for the three sub-cases): the points of
  hodge/LoSplit are all, up to a rational scale, the LoGo point P(r) = [(fn(r)·d₁, −fn(r)·d₂), (fd(r), 0)]
  (fn = c r², fd = r² + 1 − c r) for some 0 ≤ r ≤ 1/c, which hodge/LoPoint identifies with a lower-face point:
    r = 0      the point of hodge/LoZero is P(0) itself;
    r = 1/c    the point [(c d₁, −c d₂), (1, 0)] of hodge/LoClampHit times (1/c)² is P(1/c).
    lo_r0       AngleLeN for the LoZero point ⇒ AngleLeN for P(0)
    lo_rclamp   AngleLeN for the clamp point ⇒ AngleLeN for P(1/c)
  Lean 4 core plus hodge/AngScaleN, hodge/OctBis. Proofs by hand.
-/
import hodge.AngScaleN
import hodge.OctBis

namespace LoRForm
open Open.HodgeF LibRat Open.RQ OctBis AngScaleN LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem lo_r0 (z0 z1 d : GQ) (c e : Q)
    (h : AngleLeN [z0, z1] [(M ratR.zero d.1, N (M ratR.zero d.2)), (ratR.one, ratR.zero)] e) :
    AngleLeN [z0, z1] [(M (fn c ratR.zero) d.1, N (M (fn c ratR.zero) d.2)), (fd c ratR.zero, ratR.zero)] e := by
  have e1 : fn c ratR.zero = ratR.zero := by
    show M c (M ratR.zero ratR.zero) = ratR.zero
    lib_ring
  have e2 : fd c ratR.zero = ratR.one := by
    show A (A (M ratR.zero ratR.zero) ratR.one) (N (M c ratR.zero)) = ratR.one
    lib_ring
  rw [e1, e2]
  exact h

theorem lo_rclamp (z0 z1 d : GQ) (c ic e : Q) (hci : M c ic = ratR.one)
    (h : AngleLeN [z0, z1] [(M c d.1, N (M c d.2)), (ratR.one, ratR.zero)] e) :
    AngleLeN [z0, z1] [(M (fn c ic) d.1, N (M (fn c ic) d.2)), (fd c ic, ratR.zero)] e := by
  have hs := ang_scale z0 z1 _ _ e (M ic ic) h
  have p1 : gs (M ic ic) (M c d.1, N (M c d.2)) = (M (fn c ic) d.1, N (M (fn c ic) d.2)) := by
    show (M (M ic ic) (M c d.1), M (M ic ic) (N (M c d.2))) = (M (M c (M ic ic)) d.1, N (M (M c (M ic ic)) d.2))
    have a1 : M (M ic ic) (M c d.1) = M (M c (M ic ic)) d.1 := by lib_ring
    have a2 : M (M ic ic) (N (M c d.2)) = N (M (M c (M ic ic)) d.2) := by lib_ring
    rw [a1, a2]
  have p2 : gs (M ic ic) (ratR.one, ratR.zero) = (fd c ic, ratR.zero) := by
    show (M (M ic ic) ratR.one, M (M ic ic) ratR.zero) = (A (A (M ic ic) ratR.one) (N (M c ic)), ratR.zero)
    have b1 : A (A (M ic ic) ratR.one) (N (M c ic)) = M (M ic ic) ratR.one := by
      rw [hci]
      lib_ring
    have b2 : M (M ic ic) ratR.zero = ratR.zero := by lib_ring
    rw [b1, b2]
  rw [p1, p2] at hs
  exact hs

end LoRForm

#print axioms LoRForm.lo_r0
#print axioms LoRForm.lo_rclamp
