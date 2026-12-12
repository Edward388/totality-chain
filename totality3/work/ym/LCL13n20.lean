/- ym/LCL13n20 — index n = 20 of ym/LCL13 (see that file's header). -/
import ym.LCL13b

namespace LCL13

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T20 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 483) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 9) (Y 12)) (K.mul (Y 10) (Y 11))) (K.mul (Y 11) (Y 10))) (K.mul (Y 11) (Y 12))) (K.mul (Y 12) (Y 9))) (K.mul (Y 12) (Y 11))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 9) (Y 12)) (K.mul (Y 10) (Y 11))) (K.mul (Y 11) (Y 10))) (K.mul (Y 11) (Y 12))) (K.mul (Y 12) (Y 9))) (K.mul (Y 12) (Y 11))))) (K.mul (LibRing.castN K 484) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 8) (Y 12)) (K.mul (Y 9) (Y 11))) (K.mul (Y 10) (Y 10))) (K.mul (Y 10) (Y 12))) (K.mul (Y 11) (Y 9))) (K.mul (Y 11) (Y 11))) (K.mul (Y 12) (Y 8))) (K.mul (Y 12) (Y 10))) (K.mul (Y 12) (Y 12))) (K.add (K.add (K.add (K.mul (Y 10) (Y 12)) (K.mul (Y 11) (Y 11))) (K.mul (Y 12) (Y 10))) (K.mul (Y 12) (Y 12))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert20 (Y : Nat → R) (h5 : Y 13 = K.zero) (h6 : Y 14 = K.zero) : T20 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 984) (K.mul (LibRing.sub K (K.mul (K.add (Y 9) (Y 11)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 10))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13))))) (K.mul (LibRing.castN K 968) (K.mul (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 11))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 13)))))) (K.mul (LibRing.castN K 952) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 13)))))) (K.mul (LibRing.castN K 968) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13)))))) (K.mul (LibRing.castN K 468) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 13)))))) (K.mul (LibRing.castN K 936) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 13)))))) (K.mul (LibRing.castN K 968) (K.mul (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 11))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12)))))) (K.mul (LibRing.castN K 480) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 12)))))) (K.mul (LibRing.castN K 2888) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 13)))))) (K.mul (LibRing.castN K 968) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 13)))))) (K.mul (LibRing.castN K 484) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12)))))) (K.mul (LibRing.castN K 968) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 12)) (K.mul (K.add (Y 11) (Y 13)) (Y 13)))))) (K.mul (LibRing.castN K 2404) (K.mul (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 13))) (LibRing.sub K (K.mul (K.add (Y 12) (Y 14)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 13)))))) := by
  rw [show T20 K Y = (LibRing.sub K (K.mul (LibRing.castN K 483) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 9) (Y 12)) (K.mul (Y 10) (Y 11))) (K.mul (Y 11) (Y 10))) (K.mul (Y 11) (Y 12))) (K.mul (Y 12) (Y 9))) (K.mul (Y 12) (Y 11))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 9) (Y 12)) (K.mul (Y 10) (Y 11))) (K.mul (Y 11) (Y 10))) (K.mul (Y 11) (Y 12))) (K.mul (Y 12) (Y 9))) (K.mul (Y 12) (Y 11))))) (K.mul (LibRing.castN K 484) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 8) (Y 12)) (K.mul (Y 9) (Y 11))) (K.mul (Y 10) (Y 10))) (K.mul (Y 10) (Y 12))) (K.mul (Y 11) (Y 9))) (K.mul (Y 11) (Y 11))) (K.mul (Y 12) (Y 8))) (K.mul (Y 12) (Y 10))) (K.mul (Y 12) (Y 12))) (K.add (K.add (K.add (K.mul (Y 10) (Y 12)) (K.mul (Y 11) (Y 11))) (K.mul (Y 12) (Y 10))) (K.mul (Y 12) (Y 12)))))) from rfl, h5, h6]
  ring_z

set_option maxRecDepth 2000000 in
theorem lc20 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 13 = K.zero) (h6 : Y 14 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T20 K Y) := by
  rw [cert20 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 984) (O.mul_nonneg _ _ (hD 9 1) (hD 12 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 968) (O.mul_nonneg _ _ (hD 9 2) (hD 11 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 952) (O.mul_nonneg _ _ (hD 9 3) (hD 10 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 968) (O.mul_nonneg _ _ (hD 9 3) (hD 12 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 468) (O.mul_nonneg _ _ (hD 9 4) (hD 9 4)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 936) (O.mul_nonneg _ _ (hD 9 4) (hD 11 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 968) (O.mul_nonneg _ _ (hD 10 1) (hD 11 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 480) (O.mul_nonneg _ _ (hD 10 2) (hD 10 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2888) (O.mul_nonneg _ _ (hD 10 2) (hD 11 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 968) (O.mul_nonneg _ _ (hD 10 3) (hD 10 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 484) (O.mul_nonneg _ _ (hD 11 1) (hD 11 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 968) (O.mul_nonneg _ _ (hD 11 1) (hD 12 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2404) (O.mul_nonneg _ _ (hD 11 2) (hD 11 2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit20 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]) :
    O.le (K.mul (LibRing.castN K 484) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 20) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 22))) (K.mul (LibRing.castN K 483) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 21) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 21))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc20 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 hXg)
  rw [cgc20, cgc21, cgc22]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 484) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 9) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 11))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 10))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 9))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 11))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 8))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 10))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12)))) ((K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 11))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 10))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] 12)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 13 at index n = 20**: 484 c_20 c_22 ≤ 483 c_21² -/
theorem prod_lc20 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) :
    O.le (K.mul (LibRing.castN K 484) (K.mul (cgc K X X 20) (cgc K X X 22))) (K.mul (LibRing.castN K 483) (K.mul (cgc K X X 21) (cgc K X X 21))) := by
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
                            | nil => exact lit20 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 hXg
                            | cons y13 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))))))

end LCL13

#print axioms LCL13.cert20
#print axioms LCL13.lc20
#print axioms LCL13.lit20
#print axioms LCL13.prod_lc20
