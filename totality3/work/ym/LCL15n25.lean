/- ym/LCL15n25 — index n = 25 of ym/LCL15 (see that file's header). -/
import ym.LCL15b
import ym.RingZT

namespace LCL15

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T25 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 728) (K.mul (K.add (K.add (K.add (K.mul (Y 12) (Y 14)) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14))) (K.add (K.add (K.add (K.mul (Y 12) (Y 14)) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14))))) (K.mul (LibRing.castN K 729) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 11) (Y 14)) (K.mul (Y 12) (Y 13))) (K.mul (Y 13) (Y 12))) (K.mul (Y 13) (Y 14))) (K.mul (Y 14) (Y 11))) (K.mul (Y 14) (Y 13))) (K.add (K.mul (Y 13) (Y 14)) (K.mul (Y 14) (Y 13))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert25 (Y : Nat → R) (h5 : Y 15 = K.zero) (h6 : Y 16 = K.zero) : T25 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 1464) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15))))) (K.mul (LibRing.castN K 1452) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15)))))) (K.mul (LibRing.castN K 720) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 15)))))) (K.mul (LibRing.castN K 728) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15)))))) (K.mul (LibRing.castN K 2904) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 15)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15)))))) := by
  rw [show T25 K Y = (LibRing.sub K (K.mul (LibRing.castN K 728) (K.mul (K.add (K.add (K.add (K.mul (Y 12) (Y 14)) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14))) (K.add (K.add (K.add (K.mul (Y 12) (Y 14)) (K.mul (Y 13) (Y 13))) (K.mul (Y 14) (Y 12))) (K.mul (Y 14) (Y 14))))) (K.mul (LibRing.castN K 729) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 11) (Y 14)) (K.mul (Y 12) (Y 13))) (K.mul (Y 13) (Y 12))) (K.mul (Y 13) (Y 14))) (K.mul (Y 14) (Y 11))) (K.mul (Y 14) (Y 13))) (K.add (K.mul (Y 13) (Y 14)) (K.mul (Y 14) (Y 13)))))) from rfl, h5, h6]
  ring_zt

set_option maxRecDepth 2000000 in
theorem lc25 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 15 = K.zero) (h6 : Y 16 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T25 K Y) := by
  rw [cert25 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1464) (O.mul_nonneg _ _ (hD 12 1) (hD 14 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1452) (O.mul_nonneg _ _ (hD 12 2) (hD 13 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 720) (O.mul_nonneg _ _ (hD 12 3) (hD 12 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 728) (O.mul_nonneg _ _ (hD 13 1) (hD 13 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 13 1) (hD 14 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2904) (O.mul_nonneg _ _ (hD 13 2) (hD 13 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 14 1) (hD 14 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit25 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14]) :
    O.le (K.mul (LibRing.castN K 729) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 25) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 27))) (K.mul (LibRing.castN K 728) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 26) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 26))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc25 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 hXg)
  rw [cgc25, cgc26, cgc27]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 729) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 12))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 11))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13)))) ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 15 at index n = 25**: 729 c_25 c_27 ≤ 728 c_26² -/
theorem prod_lc25 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 15) :
    O.le (K.mul (LibRing.castN K 729) (K.mul (cgc K X X 25) (cgc K X X 27))) (K.mul (LibRing.castN K 728) (K.mul (cgc K X X 26) (cgc K X X 26))) := by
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
                                | nil => exact lit25 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 hXg
                                | cons y15 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))))))))

end LCL15

#print axioms LCL15.cert25
#print axioms LCL15.lc25
#print axioms LCL15.lit25
#print axioms LCL15.prod_lc25
