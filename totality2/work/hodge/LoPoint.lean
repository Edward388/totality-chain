/-
  hodge/LoPoint.lean — HODGE goal HC-T1c-e5 (onto, lower case: the chart point of hodge/LoSplit is a lower-face
  point): for a unit direction d (|d|² = 1), c = |d₁| + |d₂| and r ≥ 0, the lower-chart point of w = r·d
  (hodge/OctLoHit.lo_hit, height |w|₁ = r·c) is twice the point [(fn d₁, −fn d₂), (fd, 0)] used by hodge/LoGo,
  fn = c r², fd = r² + 1 − c r.
    sq_inj       a, b ≥ 0 and a² = b² ⇒ a = b
    abs_mul      |r x| = r |x| for r ≥ 0
    lo_point     loL (r d) (|r d₁| + |r d₂|) = [2·(fn d₁, −fn d₂), 2·(fd, 0)]
  Lean 4 core plus hodge/AngScaleN, hodge/OctLoHit, hodge/OneLe, hodge/OctBis. Proofs by hand.
-/
import hodge.AngScaleN
import hodge.OctLoHit
import hodge.OneLe
import hodge.OctBis

namespace LoPoint
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox OctBis QAbs AngScaleN LoWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- a, b ≥ 0, a² = b² ⇒ a = b. -/
theorem sq_inj (a b : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) (h : M a a = M b b) : a = b := by
  have z : M (A a (N b)) (A a b) = ratR.zero := by
    have e : M (A a (N b)) (A a b) = A (M a a) (N (M b b)) := by lib_ring
    rw [e, h]
    lib_ring
  cases LibRat.rat_noZD _ _ z with
  | inl h0 =>
    have e : a = A (A a (N b)) b := by lib_ring
    rw [e, h0]
    lib_ring
  | inr h0 =>
    have e : N a = b := by
      have e1 : N a = A (N (A a b)) b := by lib_ring
      rw [e1, h0]
      lib_ring
    have hna : ratPos.nn (N a) := by
      rw [e]
      exact hb
    have a0 : a = ratR.zero := LibRat.rat_antisymm a ha hna
    have b0 : b = ratR.zero := by
      rw [← e, a0]
      lib_ring
    rw [a0, b0]

/-- |r x| = r |x| for r ≥ 0. -/
theorem abs_mul (r x : Q) (hr : ratPos.nn r) : absQ (M r x) = M r (absQ x) := by
  apply sq_inj _ _ (abs_nn _) (ratPos.nn_mul _ _ hr (abs_nn _))
  have e1 : mulQ (absQ (M r x)) (absQ (M r x)) = mulQ (M r x) (M r x) := abs_sq _
  have e2 : mulQ (absQ x) (absQ x) = mulQ x x := abs_sq _
  have e3 : M (M r (absQ x)) (M r (absQ x)) = M (M r r) (M (absQ x) (absQ x)) := by lib_ring
  have e4 : M (M r x) (M r x) = M (M r r) (M x x) := by lib_ring
  show M (absQ (M r x)) (absQ (M r x)) = M (M r (absQ x)) (M r (absQ x))
  have e1' : M (absQ (M r x)) (absQ (M r x)) = M (M r x) (M r x) := e1
  have e2' : M (absQ x) (absQ x) = M x x := e2
  rw [e1', e3, e2', e4]

/-- **The lower-chart point of r·d is twice the LoGo point.** -/
theorem lo_point (r : Q) (hr : ratPos.nn r) (d : GQ) (hd : nd d = ratR.one) :
    loL (gs r d) (A (absQ (gs r d).1) (absQ (gs r d).2))
      = [gs T2 (M (fn (A (absQ d.1) (absQ d.2)) r) d.1, N (M (fn (A (absQ d.1) (absQ d.2)) r) d.2)),
         gs T2 (fd (A (absQ d.1) (absQ d.2)) r, ratR.zero)] := by
  have em : A (absQ (gs r d).1) (absQ (gs r d).2) = M r (A (absQ d.1) (absQ d.2)) := by
    show A (absQ (M r d.1)) (absQ (M r d.2)) = M r (A (absQ d.1) (absQ d.2))
    rw [abs_mul r d.1 hr, abs_mul r d.2 hr]
    lib_ring
  rw [em]
  have hd' : A (M d.1 d.1) (M d.2 d.2) = ratR.one := hd
  generalize A (absQ d.1) (absQ d.2) = c
  have p1 : gscale (addQ (M r c) (M r c)) (gconj (gs r d))
      = gs T2 (M (fn c r) d.1, N (M (fn c r) d.2)) := by
    show (M (A (M r c) (M r c)) (M r d.1), M (A (M r c) (M r c)) (N (M r d.2)))
      = (M T2 (M (M c (M r r)) d.1), M T2 (N (M (M c (M r r)) d.2)))
    have a1 : M (A (M r c) (M r c)) (M r d.1) = M T2 (M (M c (M r r)) d.1) := by lib_ring
    have a2 : M (A (M r c) (M r c)) (N (M r d.2)) = M T2 (N (M (M c (M r r)) d.2)) := by lib_ring
    rw [a1, a2]
  have p2 : (subQ (addQ (addQ (gnorm2 (gs r d)) (gnorm2 (gs r d))) (addQ oneQ oneQ)) (addQ (M r c) (M r c)), zeroQ)
      = gs T2 (fd c r, ratR.zero) := by
    show (A (A (A (A (M (M r d.1) (M r d.1)) (M (M r d.2) (M r d.2))) (A (M (M r d.1) (M r d.1)) (M (M r d.2) (M r d.2))))
        T2) (N (A (M r c) (M r c))), ratR.zero)
      = (M T2 (A (A (M r r) ratR.one) (N (M c r))), M T2 ratR.zero)
    have b1 : A (A (A (M (M r d.1) (M r d.1)) (M (M r d.2) (M r d.2))) (A (M (M r d.1) (M r d.1)) (M (M r d.2) (M r d.2))))
        T2 = A (M (A (M r r) (M r r)) (A (M d.1 d.1) (M d.2 d.2))) T2 := by lib_ring
    have b2 : M T2 ratR.zero = ratR.zero := by lib_ring
    rw [b1, hd', b2]
    have b3 : A (A (M (A (M r r) (M r r)) ratR.one) T2) (N (A (M r c) (M r c)))
        = M T2 (A (A (M r r) ratR.one) (N (M c r))) := by lib_ring
    rw [b3]
  show [gscale (addQ (M r c) (M r c)) (gconj (gs r d)),
      (subQ (addQ (addQ (gnorm2 (gs r d)) (gnorm2 (gs r d))) (addQ oneQ oneQ)) (addQ (M r c) (M r c)), zeroQ)] = _
  rw [p1, p2]

end LoPoint

#print axioms LoPoint.sq_inj
#print axioms LoPoint.abs_mul
#print axioms LoPoint.lo_point
