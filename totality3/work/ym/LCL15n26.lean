/- ym/LCL15n26 — index n = 26 of ym/LCL15 (see that file's header). -/
import ym.LCL15b
import ym.RingZT

namespace LCL15

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T26 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 783) (K.mul (K.add (K.mul (Y 13) (Y 14)) (K.mul (Y 14) (Y 13))) (K.add (K.mul (Y 13) (Y 14)) (K.mul (Y 14) (Y 13))))) (K.mul (LibRing.castN K 784) (K.mul (K.add (K.add (K.add (K.mul (Y 12) (Y 14)) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14))) (K.mul (Y 14) (Y 14)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert26 (Y : Nat → R) (h5 : Y 15 = K.zero) (h6 : Y 16 = K.zero) : T26 K Y = (K.add (K.add (K.mul (LibRing.castN K 1568) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15))))) (K.mul (LibRing.castN K 780) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15)))))) (K.mul (LibRing.castN K 784) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15)))))) := by
  rw [show T26 K Y = (LibRing.sub K (K.mul (LibRing.castN K 783) (K.mul (K.add (K.mul (Y 13) (Y 14)) (K.mul (Y 14) (Y 13))) (K.add (K.mul (Y 13) (Y 14)) (K.mul (Y 14) (Y 13))))) (K.mul (LibRing.castN K 784) (K.mul (K.add (K.add (K.add (K.mul (Y 12) (Y 14)) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14))) (K.mul (Y 14) (Y 14))))) from rfl, h5, h6]
  ring_zt

set_option maxRecDepth 2000000 in
theorem lc26 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 15 = K.zero) (h6 : Y 16 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T26 K Y) := by
  rw [cert26 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1568) (O.mul_nonneg _ _ (hD 13 1) (hD 14 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 780) (O.mul_nonneg _ _ (hD 13 2) (hD 13 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 784) (O.mul_nonneg _ _ (hD 14 1) (hD 14 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit26 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14]) :
    O.le (K.mul (LibRing.castN K 784) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 26) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 28))) (K.mul (LibRing.castN K 783) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 27) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 27))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc26 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 hXg)
  rw [cgc26, cgc27, cgc28]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 784) (K.mul ((K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14)))) ((K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 15 at index n = 26**: 784 c_26 c_28 ≤ 783 c_27² -/
theorem prod_lc26 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 15) :
    O.le (K.mul (LibRing.castN K 784) (K.mul (cgc K X X 26) (cgc K X X 28))) (K.mul (LibRing.castN K 783) (K.mul (cgc K X X 27) (cgc K X X 27))) := by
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
                                | nil => exact lit26 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 hXg
                                | cons y15 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))))))))

end LCL15

#print axioms LCL15.cert26
#print axioms LCL15.lc26
#print axioms LCL15.lit26
#print axioms LCL15.prod_lc26
