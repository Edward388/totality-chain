/-
  ym/FJ3 — T45, G56e-4b3: comparison (B) of UMid for j ≥ 1 (written j + 1) on every window n = m + 1 with
      m(m + j)x ≤ 8,  (m + j)x ≤ 1,  0 < x = 1 − Q² ≤ 1/100,
  with no condition on j: 8jx ≤ 3 is FJ2.b_j (uniform cover B3), 8jx ≥ 3 is BDom.b_dom (first-term dominance,
  every window).  Lean 4 core only, no axioms.
-/
import ym.FJ2
import ym.BDom

namespace FJ3

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem b_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hxp : YMChain.Pos K O (K.add K.one (K.neg (pwR K Q 2))))
    (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) (K.add K.one (K.neg (pwR K Q 2)))))))
    (j m : Nat)
    (hw : O.le (K.mul (K.mul (cN K m) (K.add (cN K m) (cN K (j + 1)))) (K.add K.one (K.neg (pwR K Q 2)))) (cN K 8))
    (hn : O.le (K.mul (K.add (cN K m) (cN K (j + 1))) (K.add K.one (K.neg (pwR K Q 2)))) K.one) :
    O.le (K.mul (pwR K Q (4 * (j + 1) + 2)) (DiagWin.Ew K Q (j + 1) (m + 1))) (DiagWin.Ew K Q (j + 1 + 1) (m + 1)) := by
  cases O.le_total (K.mul (cN K 8) (K.mul (cN K (j + 1)) (K.add K.one (K.neg (pwR K Q 2))))) (cN K 3) with
  | inl h => exact FJ2.b_j K O h1 h10 Q hQ0 hQ1 hxp hx1 j m h hw hn
  | inr h => exact BDom.b_dom K O h1 h10 Q hQ0 hQ1 (j + 1) (m + 1) hx1 (BDom.subNN K O _ _ h)

end FJ3

#print axioms FJ3.b_all
