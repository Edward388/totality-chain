/-
  ym/WTail — T45, W-pos, pair route: covering of the parameter range a ≥ 31, 0 ≤ x, 100·x ≤ 1, 3 ≤ a·(a·x) by the
  regions of the pair tail bracket 2·Alt_m + bd (m = 10a³), split by the total order:
    tail_IIw   10·w ≤ 7  ⇒  bracket ≥ 0             (5w ≤ 2: VTailIIa.tail_IIa; 2 ≤ 5w: VTailII.tail_IIb)
    tail_cov   bracket ≥ 0, given region I (50·a·x ≤ 9, 4·xo·x ≤ 1, 7 ≤ 10w) as a hypothesis:
               10w ≤ 7 is region II; else 9 ≤ 50·a·x gives 10w ≤ 7 (WCover.w_le); else 1 ≤ 4·xo·x is region I-b
               (VTailIb.tail_Ib) and 4·xo·x ≤ 1 is region I.
  Lean 4 core only, no axioms.
-/
import ym.WTailII
import ym.VTailIb

namespace WTail

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **region II by w alone** -/
theorem tail_IIw (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (ha : 31 ≤ a)
    (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (w7 : O.le (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 7)) (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) a xo (VFarI.mF a)) := by
  cases O.le_total (K.mul (cN K 5) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 2) with
  | inl h => exact VTailIIa.tail_IIa K O h1 h10 x a xo ⟨ha, h, hx0, hx100, hx1⟩
  | inr h => exact VTailII.tail_IIb K O h1 h10 x a xo ⟨ha, WTailII.dbl K O _ h, w7, hx0, hx100, hx1⟩ hZ

/-- **the covering**: the bracket is nonnegative once it is on region I -/
theorem tail_cov (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (ha : 31 ≤ a)
    (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) (hZ : Pos K O (K.add K.one (K.neg x)))
    (hI : O.le (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9) → O.le (K.mul (cN K 4) (K.mul (cN K xo) x)) K.one →
      O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) a xo (VFarI.mF a))) :
    O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) a xo (VFarI.mF a)) := by
  cases O.le_total (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 7) with
  | inl w7 => exact tail_IIw K O h1 h10 x a xo ha hx0 hx1 hx100 w7 hZ
  | inr w7 =>
    cases O.le_total (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9) with
    | inr h9 => exact tail_IIw K O h1 h10 x a xo ha hx0 hx1 hx100 (WCover.w_le K O h1 h10 x hx0 hx1 hx100 a h9) hZ
    | inl hu =>
      cases O.le_total (K.mul (cN K 4) (K.mul (cN K xo) x)) K.one with
      | inl ht => exact hI hu ht
      | inr ht => exact VTailIb.tail_Ib K O h1 h10 x a xo ⟨ha, w7, hv, hu, ht, hx0, hx100, hx1⟩ hZ

end WTail

#print axioms WTail.tail_IIw
#print axioms WTail.tail_cov
