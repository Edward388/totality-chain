/- ym/LCL14n23 — index n = 23 of ym/LCL14 (see that file's header). -/
import ym.LCL14b

namespace LCL14

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T23 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 624) (K.mul (K.add (K.add (K.add (K.mul (Y 11) (Y 13)) (K.mul (Y 12) (Y 12))) (K.mul (Y 13) (Y 11))) (K.mul (Y 13) (Y 13))) (K.add (K.add (K.add (K.mul (Y 11) (Y 13)) (K.mul (Y 12) (Y 12))) (K.mul (Y 13) (Y 11))) (K.mul (Y 13) (Y 13))))) (K.mul (LibRing.castN K 625) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 10) (Y 13)) (K.mul (Y 11) (Y 12))) (K.mul (Y 12) (Y 11))) (K.mul (Y 12) (Y 13))) (K.mul (Y 13) (Y 10))) (K.mul (Y 13) (Y 12))) (K.add (K.mul (Y 12) (Y 13)) (K.mul (Y 13) (Y 12))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert23 (Y : Nat → R) (h5 : Y 14 = K.zero) (h6 : Y 15 = K.zero) : T23 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 1256) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14))))) (K.mul (LibRing.castN K 1244) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 14)))))) (K.mul (LibRing.castN K 616) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 14)))))) (K.mul (LibRing.castN K 624) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14)))))) (K.mul (LibRing.castN K 2488) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 14)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14))) (LibRing.sub K (K.mul (K.add (Y 13) (Y 15)) (Y 13)) (K.mul (K.add (Y 12) (Y 14)) (Y 14)))))) := by
  rw [show T23 K Y = (LibRing.sub K (K.mul (LibRing.castN K 624) (K.mul (K.add (K.add (K.add (K.mul (Y 11) (Y 13)) (K.mul (Y 12) (Y 12))) (K.mul (Y 13) (Y 11))) (K.mul (Y 13) (Y 13))) (K.add (K.add (K.add (K.mul (Y 11) (Y 13)) (K.mul (Y 12) (Y 12))) (K.mul (Y 13) (Y 11))) (K.mul (Y 13) (Y 13))))) (K.mul (LibRing.castN K 625) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 10) (Y 13)) (K.mul (Y 11) (Y 12))) (K.mul (Y 12) (Y 11))) (K.mul (Y 12) (Y 13))) (K.mul (Y 13) (Y 10))) (K.mul (Y 13) (Y 12))) (K.add (K.mul (Y 12) (Y 13)) (K.mul (Y 13) (Y 12)))))) from rfl, h5, h6]
  ring_z

set_option maxRecDepth 2000000 in
theorem lc23 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 14 = K.zero) (h6 : Y 15 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T23 K Y) := by
  rw [cert23 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1256) (O.mul_nonneg _ _ (hD 11 1) (hD 13 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1244) (O.mul_nonneg _ _ (hD 11 2) (hD 12 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 616) (O.mul_nonneg _ _ (hD 11 3) (hD 11 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 624) (O.mul_nonneg _ _ (hD 12 1) (hD 12 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 12 1) (hD 13 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2488) (O.mul_nonneg _ _ (hD 12 2) (hD 12 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 13 1) (hD 13 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit23 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13]) :
    O.le (K.mul (LibRing.castN K 625) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 23) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 25))) (K.mul (LibRing.castN K 624) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 24) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 24))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc23 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 hXg)
  rw [cgc23, cgc24, cgc25]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 625) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 13)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 12))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 11))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 13))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 10))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 12)))) ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 13)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 13) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13] 12)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 14 at index n = 23**: 625 c_23 c_25 ≤ 624 c_24² -/
theorem prod_lc23 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) :
    O.le (K.mul (LibRing.castN K 625) (K.mul (cgc K X X 23) (cgc K X X 25))) (K.mul (LibRing.castN K 624) (K.mul (cgc K X X 24) (cgc K X X 24))) := by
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
                              | nil => exact lit23 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 hXg
                              | cons y14 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))))))))))

end LCL14

#print axioms LCL14.cert23
#print axioms LCL14.lc23
#print axioms LCL14.lit23
#print axioms LCL14.prod_lc23
