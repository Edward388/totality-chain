/- ym/LCL11n19 — index n = 19 of ym/LCL11 (see that file's header). -/
import ym.LCL11b

namespace LCL11

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T19 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 440) (K.mul (K.mul (Y 10) (Y 10)) (K.mul (Y 10) (Y 10)))) (K.mul (LibRing.castN K 441) (K.mul (K.add (K.mul (Y 9) (Y 10)) (K.mul (Y 10) (Y 9))) K.zero)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert19 (Y : Nat → R) (h5 : Y 11 = K.zero) (h6 : Y 12 = K.zero) : T19 K Y = (K.mul (LibRing.castN K 440) (K.mul (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 11))) (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 11))))) := by
  rw [show T19 K Y = (LibRing.sub K (K.mul (LibRing.castN K 440) (K.mul (K.mul (Y 10) (Y 10)) (K.mul (Y 10) (Y 10)))) (K.mul (LibRing.castN K 441) (K.mul (K.add (K.mul (Y 9) (Y 10)) (K.mul (Y 10) (Y 9))) K.zero))) from rfl, h5, h6]
  ring_z

set_option maxRecDepth 2000000 in
theorem lc19 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 11 = K.zero) (h6 : Y 12 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T19 K Y) := by
  rw [cert19 K Y h5 h6]
  exact (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 440) (O.mul_nonneg _ _ (hD 10 1) (hD 10 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit19 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10]) :
    O.le (K.mul (LibRing.castN K 441) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] 19) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] 21))) (K.mul (LibRing.castN K 440) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] 20) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] 20))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc19 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 hXg)
  rw [cgc19, cgc20, cgc21]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 441) (K.mul ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] 9) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] 10)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] 9)))) (K.zero))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 11 at index n = 19**: 441 c_19 c_21 ≤ 440 c_20² -/
theorem prod_lc19 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) :
    O.le (K.mul (LibRing.castN K 441) (K.mul (cgc K X X 19) (cgc K X X 21))) (K.mul (LibRing.castN K 440) (K.mul (cgc K X X 20) (cgc K X X 20))) := by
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
                        | nil => exact lit19 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 hXg
                        | cons y11 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))))

end LCL11

#print axioms LCL11.cert19
#print axioms LCL11.lc19
#print axioms LCL11.lit19
#print axioms LCL11.prod_lc19
