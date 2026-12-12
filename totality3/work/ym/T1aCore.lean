/-
  ym/T1aCore — T45, G56e-4b5 (T1a): the ring-level inequalities behind 9G_1 − 5G_2 + G_3 ≥ 0
  (Boole K = 3 head ≥ G_1/4). With w = q^{2S+3} ∈ [0,1] and w ≤ q²:
      core2   S ≥ 2:  0 ≤ 9(2S+1) − 20(S+1)w + (6S+9)q²w²
      core1   S = 1:  0 ≤ 27 − 40w + 15q²w²
  Explicit sums of nonnegative terms: (6S+9)(q²−w)w² + (6S+9)(w−1)²(w+2) + (6(S−2)+3)(1−w) + (4(S−2)+6)w, and
  for S = 1 the tangent at a = 47/50 (scaled by 125000).
  Lean 4 core only, no axioms.
-/
import ym.BDom
import ym.HeatGoodL
import ym.QuatUnit
import ym.B3Box
import ym.RingZ

namespace T1aCore

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem core2 (h1 : O.le K.zero K.one) (s w q2 : R) (hs : O.le (cN K 2) s) (hw0 : O.le K.zero w)
    (hw1 : O.le w K.one) (hwq : O.le w q2) :
    O.le K.zero (K.add (K.add (K.mul (cN K 9) (K.add (K.mul (cN K 2) s) K.one))
      (K.neg (K.mul (K.mul (cN K 20) (K.add s K.one)) w)))
      (K.mul (K.mul (K.add (K.mul (cN K 6) s) (cN K 9)) q2) (K.mul w w))) := by
  have hd : O.le K.zero (K.add s (K.neg (cN K 2))) := BDom.subNN K O _ _ hs
  have hq := BDom.subNN K O _ _ hwq
  have h1w := BDom.subNN K O _ _ hw1
  have c6 : O.le K.zero (K.add (K.mul (cN K 6) (K.add s (K.neg (cN K 2)))) (cN K 21)) :=
    HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 6) hd) (BDom.cnn K O h1 21)
  have T1 := O.mul_nonneg _ _ c6 (O.mul_nonneg _ _ hq (QuatUnit.sq_nn K O w))
  have T2 := O.mul_nonneg _ _ c6 (O.mul_nonneg _ _ (QuatUnit.sq_nn K O (K.add w (K.neg K.one)))
      (HeatGoodL.add_nn K O _ _ hw0 (BDom.cnn K O h1 2)))
  have T3 := O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 6) hd) (BDom.cnn K O h1 3)) h1w
  have T4 := O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 4) hd) (BDom.cnn K O h1 6)) hw0
  have hsum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ T1 T2) (HeatGoodL.add_nn K O _ _ T3 T4)
  refine O.le_trans _ _ _ hsum (N0Close.le_eq K O _ _ ?_)
  unfold SU2Char.cN; ring_z

theorem core1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w q2 : R) (hw0 : O.le K.zero w)
    (hw1 : O.le w K.one) (hwq : O.le w q2) :
    O.le K.zero (K.add (K.add (cN K 27) (K.neg (K.mul (cN K 40) w))) (K.mul (K.mul (cN K 15) q2) (K.mul w w))) := by
  have hq := BDom.subNN K O _ _ hwq
  have h1w := BDom.subNN K O _ _ hw1
  have T1 := O.mul_nonneg _ _ (BDom.cnn K O h1 1875000) (O.mul_nonneg _ _ hq (QuatUnit.sq_nn K O w))
  have T2 := O.mul_nonneg _ _ (BDom.cnn K O h1 15)
    (O.mul_nonneg _ _ (QuatUnit.sq_nn K O (K.add (K.mul (cN K 50) w) (K.neg (cN K 47))))
      (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 50) hw0) (BDom.cnn K O h1 94)))
  have T3 := O.mul_nonneg _ _ (BDom.cnn K O h1 29750) h1w
  have hsum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ T1 T2) (HeatGoodL.add_nn K O _ _ T3 (BDom.cnn K O h1 230560))
  have hP : YMChain.Pos K O (cN K 125000) := BDom.posS K O h1 h10 124999
  apply B3Box.cancelN K O (cN K 125000) _ _ hP
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)) (O.le_trans _ _ _ hsum (N0Close.le_eq K O _ _ ?_))
  unfold SU2Char.cN; ring_z

end T1aCore

#print axioms T1aCore.core2
#print axioms T1aCore.core1
