/- ym/LCL15n27 — index n = 27 of ym/LCL15 (see that file's header). -/
import ym.LCL15b
import ym.RingZT

namespace LCL15

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T27 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 840) (K.mul (K.mul (Y 14) (Y 14)) (K.mul (Y 14) (Y 14)))) (K.mul (LibRing.castN K 841) (K.mul (K.add (K.mul (Y 13) (Y 14)) (K.mul (Y 14) (Y 13))) K.zero)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert27 (Y : Nat → R) (h5 : Y 15 = K.zero) (h6 : Y 16 = K.zero) : T27 K Y = (K.mul (LibRing.castN K 840) (K.mul (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15))) (LibRing.sub K (K.mul (K.add (Y 14) (Y 16)) (Y 14)) (K.mul (K.add (Y 13) (Y 15)) (Y 15))))) := by
  rw [show T27 K Y = (LibRing.sub K (K.mul (LibRing.castN K 840) (K.mul (K.mul (Y 14) (Y 14)) (K.mul (Y 14) (Y 14)))) (K.mul (LibRing.castN K 841) (K.mul (K.add (K.mul (Y 13) (Y 14)) (K.mul (Y 14) (Y 13))) K.zero))) from rfl, h5, h6]
  ring_zt

set_option maxRecDepth 2000000 in
theorem lc27 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 15 = K.zero) (h6 : Y 16 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T27 K Y) := by
  rw [cert27 K Y h5 h6]
  exact (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 840) (O.mul_nonneg _ _ (hD 14 1) (hD 14 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit27 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14]) :
    O.le (K.mul (LibRing.castN K 841) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 27) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 29))) (K.mul (LibRing.castN K 840) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 28) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 28))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc27 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 hXg)
  rw [cgc27, cgc28, cgc29]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 841) (K.mul ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 14) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] 13)))) (K.zero))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 15 at index n = 27**: 841 c_27 c_29 ≤ 840 c_28² -/
theorem prod_lc27 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 15) :
    O.le (K.mul (LibRing.castN K 841) (K.mul (cgc K X X 27) (cgc K X X 29))) (K.mul (LibRing.castN K 840) (K.mul (cgc K X X 28) (cgc K X X 28))) := by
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
                                | nil => exact lit27 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 hXg
                                | cons y15 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))))))))

end LCL15

#print axioms LCL15.cert27
#print axioms LCL15.lc27
#print axioms LCL15.lit27
#print axioms LCL15.prod_lc27
