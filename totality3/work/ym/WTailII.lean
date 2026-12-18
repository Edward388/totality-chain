/-
  ym/WTailII — T45, W-pos, pair route: the pair tail bracket 2·Alt_m + bd (m = 10a³) is nonnegative on all of
  region II, i.e. whenever 9 ≤ 50·a·x (with a ≥ 31, 0 ≤ x, 100·x ≤ 1):
    w ≤ 7/10 by WCover.w_le; then 5w ≤ 2 is region IIa (VTailIIa.tail_IIa) and 2 ≤ 5w is region IIb
    (VTailII.tail_IIb), split by the total order.
  Lean 4 core only, no axioms.
-/
import ym.WCover
import ym.VTailIIa
import ym.VTailII

namespace WTailII

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 2 ≤ 5w ⇒ 4 ≤ 10w -/
theorem dbl (w : R) (h : O.le (cN K 2) (K.mul (cN K 5) w)) : O.le (cN K 4) (K.mul (cN K 10) w) := by
  have s := O.add_le_add _ _ _ _ h h
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_))
  · unfold SU2Char.cN
    ring_z
  · unfold SU2Char.cN
    ring_z

/-- **the pair tail bracket on region II** -/
theorem tail_II (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (ha : 31 ≤ a)
    (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (h9 : O.le (cN K 9) (K.mul (cN K 50) (K.mul (cN K a) x))) (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) a xo (VFarI.mF a)) := by
  have w7 := WCover.w_le K O h1 h10 x hx0 hx1 hx100 a h9
  cases O.le_total (K.mul (cN K 5) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 2) with
  | inl h => exact VTailIIa.tail_IIa K O h1 h10 x a xo ⟨ha, h, hx0, hx100, hx1⟩
  | inr h => exact VTailII.tail_IIb K O h1 h10 x a xo ⟨ha, dbl K O _ h, w7, hx0, hx100, hx1⟩ hZ

end WTailII

#print axioms WTailII.dbl
#print axioms WTailII.tail_II
