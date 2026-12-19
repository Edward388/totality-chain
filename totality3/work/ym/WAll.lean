/-
  ym/WAll — T45, W-pos, pair route: the pair tail bracket 2·Alt_m + bd (m = 10a³) is nonnegative on the whole range
  a ≥ 31, 0 ≤ x ≤ 1, 100·x ≤ 1, 0 < 1 − x, 3 ≤ a·(a·x) of the pair route (a²x < 3 is the single-ball route):
    tail_all   ym/WTail.tail_cov (regions II and I-b) with region I from ym/VTailI.tail_I.
  Lean 4 core only, no axioms.
-/
import ym.WTail
import ym.VTailI

namespace WAll

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **the pair tail bracket is nonnegative on the pair route** -/
theorem tail_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (ha : 31 ≤ a)
    (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) a xo (VFarI.mF a)) :=
  WTail.tail_cov K O h1 h10 x a xo ha hx0 hx1 hx100 hv hZ
    (fun hu ht => VTailI.tail_I K O h1 h10 x a xo (Nat.le_trans (by decide) ha) hx0 hx1 hx100 hv hu ht hZ)

end WAll

#print axioms WAll.tail_all
