/- ym/LCL13n22 — index n = 22 of ym/LCL13 (see that file's header). -/
import ym.LCL13b

namespace LCL13

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T22 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 575) (K.mul (K.add (K.mul (Y 11) (Y 12)) (K.mul (Y 12) (Y 11))) (K.add (K.mul (Y 11) (Y 12)) (K.mul (Y 12) (Y 11))))) (K.mul (LibRing.castN K 576) (K.mul (K.add (K.add (K.add (K.mul (Y 10) (Y 12)) (K.mul (Y 11) (Y 11))) (K.mul (Y 12) (Y 10))) (K.mul (Y 12) (Y 12))) (K.mul (Y 12) (Y 12)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert22 (Y : Nat → R) (h5 : Y 13 = K.zero) (h6 : Y 14 = K.zero) : T22 K Y = (K.add (K.add (K.mul (LibRing.castN K 1152) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13))))) (K.mul (LibRing.castN K 572) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 13)))))) (K.mul (LibRing.castN K 576) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13)))))) := by
  rw [show T22 K Y = (LibRing.sub K (K.mul (LibRing.castN K 575) (K.mul (K.add (K.mul (Y 11) (Y 12)) (K.mul (Y 12) (Y 11))) (K.add (K.mul (Y 11) (Y 12)) (K.mul (Y 12) (Y 11))))) (K.mul (LibRing.castN K 576) (K.mul (K.add (K.add (K.add (K.mul (Y 10) (Y 12)) (K.mul (Y 11) (Y 11))) (K.mul (Y 12) (Y 10))) (K.mul (Y 12) (Y 12))) (K.mul (Y 12) (Y 12))))) from rfl, h5, h6]
  ring_z

set_option maxRecDepth 2000000 in
theorem lc22 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 13 = K.zero) (h6 : Y 14 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T22 K Y) := by
  rw [cert22 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1152) (O.mul_nonneg _ _ (hD 11 1) (hD 12 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 572) (O.mul_nonneg _ _ (hD 11 2) (hD 11 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 576) (O.mul_nonneg _ _ (hD 12 1) (hD 12 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit22 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]) :
    O.le (K.mul (LibRing.castN K 576) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 22) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 24))) (K.mul (LibRing.castN K 575) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 23) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 23))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc22 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 hXg)
  rw [cgc22, cgc23, cgc24]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 576) (K.mul ((K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 11))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 10))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12)))) ((K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 13 at index n = 22**: 576 c_22 c_24 ≤ 575 c_23² -/
theorem prod_lc22 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) :
    O.le (K.mul (LibRing.castN K 576) (K.mul (cgc K X X 22) (cgc K X X 24))) (K.mul (LibRing.castN K 575) (K.mul (cgc K X X 23) (cgc K X X 23))) := by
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
                            | nil => exact lit22 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 hXg
                            | cons y13 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))))))

end LCL13

#print axioms LCL13.cert22
#print axioms LCL13.lc22
#print axioms LCL13.lit22
#print axioms LCL13.prod_lc22
