/- ym/LCL15n24 — index n = 24 of ym/LCL15 (see that file's header). -/
import ym.LCL15b
import ym.RingZT

namespace LCL15

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T24 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 675) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 11) (Y 14)) (K.mul (Y 12) (Y 13))) (K.mul (Y 13) (Y 12))) (K.mul (Y 13) (Y 14))) (K.mul (Y 14) (Y 11))) (K.mul (Y 14) (Y 13))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 11) (Y 14)) (K.mul (Y 12) (Y 13))) (K.mul (Y 13) (Y 12))) (K.mul (Y 13) (Y 14))) (K.mul (Y 14) (Y 11))) (K.mul (Y 14) (Y 13))))) (K.mul (LibRing.castN K 676) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 10) (Y 14)) (K.mul (Y 11) (Y 13))) (K.mul (Y 12) (Y 12))) (K.mul (Y 12) (Y 14))) (K.mul (Y 13) (Y 11))) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 10))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14))) (K.add (K.add (K.add (K.mul (Y 12) (Y 14)) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert24 (Y : Nat → R) (h5 : Y 15 = K.zero) (h6 : Y 16 = K.zero) : T24 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 1368) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15))))) (K.mul (LibRing.castN K 1352) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15)))))) (K.mul (LibRing.castN K 1336) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 15)))))) (K.mul (LibRing.castN K 1352) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15)))))) (K.mul (LibRing.castN K 660) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 15)))))) (K.mul (LibRing.castN K 1320) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15)))))) (K.mul (LibRing.castN K 1352) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14)))))) (K.mul (LibRing.castN K 672) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 14)))))) (K.mul (LibRing.castN K 4040) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15)))))) (K.mul (LibRing.castN K 1352) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 15)))))) (K.mul (LibRing.castN K 676) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14)))))) (K.mul (LibRing.castN K 1352) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15)))))) (K.mul (LibRing.castN K 3364) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15)))))) := by
  rw [show T24 K Y = (LibRing.sub K (K.mul (LibRing.castN K 675) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 11) (Y 14)) (K.mul (Y 12) (Y 13))) (K.mul (Y 13) (Y 12))) (K.mul (Y 13) (Y 14))) (K.mul (Y 14) (Y 11))) (K.mul (Y 14) (Y 13))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 11) (Y 14)) (K.mul (Y 12) (Y 13))) (K.mul (Y 13) (Y 12))) (K.mul (Y 13) (Y 14))) (K.mul (Y 14) (Y 11))) (K.mul (Y 14) (Y 13))))) (K.mul (LibRing.castN K 676) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 10) (Y 14)) (K.mul (Y 11) (Y 13))) (K.mul (Y 12) (Y 12))) (K.mul (Y 12) (Y 14))) (K.mul (Y 13) (Y 11))) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 10))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14))) (K.add (K.add (K.add (K.mul (Y 12) (Y 14)) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14)))))) from rfl, h5, h6]
  ring_zt

set_option maxRecDepth 2000000 in
theorem lc24 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 15 = K.zero) (h6 : Y 16 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T24 K Y) := by
  rw [cert24 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1368) (O.mul_nonneg _ _ (hD 11 1) (hD 14 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1352) (O.mul_nonneg _ _ (hD 11 2) (hD 13 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1336) (O.mul_nonneg _ _ (hD 11 3) (hD 12 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1352) (O.mul_nonneg _ _ (hD 11 3) (hD 14 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 660) (O.mul_nonneg _ _ (hD 11 4) (hD 11 4)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1320) (O.mul_nonneg _ _ (hD 11 4) (hD 13 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1352) (O.mul_nonneg _ _ (hD 12 1) (hD 13 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 672) (O.mul_nonneg _ _ (hD 12 2) (hD 12 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4040) (O.mul_nonneg _ _ (hD 12 2) (hD 13 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1352) (O.mul_nonneg _ _ (hD 12 3) (hD 12 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 676) (O.mul_nonneg _ _ (hD 13 1) (hD 13 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1352) (O.mul_nonneg _ _ (hD 13 1) (hD 14 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3364) (O.mul_nonneg _ _ (hD 13 2) (hD 13 2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit24 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14]) :
    O.le (K.mul (LibRing.castN K 676) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 24) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 26))) (K.mul (LibRing.castN K 675) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 25) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 25))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc24 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 hXg)
  rw [cgc24, cgc25, cgc26]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 676) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 11))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 10))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14)))) ((K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 15 at index n = 24**: 676 c_24 c_26 ≤ 675 c_25² -/
theorem prod_lc24 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 15) :
    O.le (K.mul (LibRing.castN K 676) (K.mul (cgc K X X 24) (cgc K X X 26))) (K.mul (LibRing.castN K 675) (K.mul (cgc K X X 25) (cgc K X X 25))) := by
  cases X with
  | nil => exact Nat.noConfusion hX
  | cons y0 X => cases X with
    | nil => exact Nat.noConfusion (Nat.succ.inj hX)
    | cons y1 X => cases X with
      | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hX))
      | cons y2 X => cases X with
        | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))
        | cons y3 X => cases X with
          | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))
          | cons y4 X => cases X with
            | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))
            | cons y5 X => cases X with
              | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))
              | cons y6 X => cases X with
                | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))
                | cons y7 X => cases X with
                  | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))))
                  | cons y8 X => cases X with
                    | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))
                    | cons y9 X => cases X with
                      | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))))))
                      | cons y10 X => cases X with
                        | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))))
                        | cons y11 X => cases X with
                          | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))))))))
                          | cons y12 X => cases X with
                            | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))))))
                            | cons y13 X => cases X with
                              | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))))))))))
                              | cons y14 X => cases X with
                                | nil => exact lit24 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 hXg
                                | cons y15 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))))))))

end LCL15

#print axioms LCL15.cert24
#print axioms LCL15.lc24
#print axioms LCL15.lit24
#print axioms LCL15.prod_lc24
