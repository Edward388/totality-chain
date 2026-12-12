/- ym/LCL9n12 — index n = 12 of ym/LCL9 (see that file's header). -/
import ym.LCL9b

namespace LCL9

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T12 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 195) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 5) (Y 8)) (K.mul (Y 6) (Y 7))) (K.mul (Y 7) (Y 6))) (K.mul (Y 7) (Y 8))) (K.mul (Y 8) (Y 5))) (K.mul (Y 8) (Y 7))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 5) (Y 8)) (K.mul (Y 6) (Y 7))) (K.mul (Y 7) (Y 6))) (K.mul (Y 7) (Y 8))) (K.mul (Y 8) (Y 5))) (K.mul (Y 8) (Y 7))))) (K.mul (LibRing.castN K 196) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 4) (Y 8)) (K.mul (Y 5) (Y 7))) (K.mul (Y 6) (Y 6))) (K.mul (Y 6) (Y 8))) (K.mul (Y 7) (Y 5))) (K.mul (Y 7) (Y 7))) (K.mul (Y 8) (Y 4))) (K.mul (Y 8) (Y 6))) (K.mul (Y 8) (Y 8))) (K.add (K.add (K.add (K.mul (Y 6) (Y 8)) (K.mul (Y 7) (Y 7))) (K.mul (Y 8) (Y 6))) (K.mul (Y 8) (Y 8))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert12 (Y : Nat → R) (h5 : Y 9 = K.zero) (h6 : Y 10 = K.zero) : T12 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 408) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9))))) (K.mul (LibRing.castN K 392) (K.mul (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 7))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 9)))))) (K.mul (LibRing.castN K 376) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 9)))))) (K.mul (LibRing.castN K 392) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9)))))) (K.mul (LibRing.castN K 180) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 9)))))) (K.mul (LibRing.castN K 360) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 9)))))) (K.mul (LibRing.castN K 392) (K.mul (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 7))) (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 8)))))) (K.mul (LibRing.castN K 192) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 8)))))) (K.mul (LibRing.castN K 1160) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 9)))))) (K.mul (LibRing.castN K 392) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 9)))))) (K.mul (LibRing.castN K 196) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 8)))))) (K.mul (LibRing.castN K 392) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9)))))) (K.mul (LibRing.castN K 964) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 9)))))) := by
  rw [show T12 K Y = (LibRing.sub K (K.mul (LibRing.castN K 195) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 5) (Y 8)) (K.mul (Y 6) (Y 7))) (K.mul (Y 7) (Y 6))) (K.mul (Y 7) (Y 8))) (K.mul (Y 8) (Y 5))) (K.mul (Y 8) (Y 7))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 5) (Y 8)) (K.mul (Y 6) (Y 7))) (K.mul (Y 7) (Y 6))) (K.mul (Y 7) (Y 8))) (K.mul (Y 8) (Y 5))) (K.mul (Y 8) (Y 7))))) (K.mul (LibRing.castN K 196) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 4) (Y 8)) (K.mul (Y 5) (Y 7))) (K.mul (Y 6) (Y 6))) (K.mul (Y 6) (Y 8))) (K.mul (Y 7) (Y 5))) (K.mul (Y 7) (Y 7))) (K.mul (Y 8) (Y 4))) (K.mul (Y 8) (Y 6))) (K.mul (Y 8) (Y 8))) (K.add (K.add (K.add (K.mul (Y 6) (Y 8)) (K.mul (Y 7) (Y 7))) (K.mul (Y 8) (Y 6))) (K.mul (Y 8) (Y 8)))))) from rfl, h5, h6]
  ring_z

theorem lc12 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 9 = K.zero) (h6 : Y 10 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T12 K Y) := by
  rw [cert12 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 408) (O.mul_nonneg _ _ (hD 5 1) (hD 8 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 392) (O.mul_nonneg _ _ (hD 5 2) (hD 7 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 376) (O.mul_nonneg _ _ (hD 5 3) (hD 6 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 392) (O.mul_nonneg _ _ (hD 5 3) (hD 8 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 180) (O.mul_nonneg _ _ (hD 5 4) (hD 5 4)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 360) (O.mul_nonneg _ _ (hD 5 4) (hD 7 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 392) (O.mul_nonneg _ _ (hD 6 1) (hD 7 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 192) (O.mul_nonneg _ _ (hD 6 2) (hD 6 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1160) (O.mul_nonneg _ _ (hD 6 2) (hD 7 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 392) (O.mul_nonneg _ _ (hD 6 3) (hD 6 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 196) (O.mul_nonneg _ _ (hD 7 1) (hD 7 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 392) (O.mul_nonneg _ _ (hD 7 1) (hD 8 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 964) (O.mul_nonneg _ _ (hD 7 2) (hD 7 2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit12 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8]) :
    O.le (K.mul (LibRing.castN K 196) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 12) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 14))) (K.mul (LibRing.castN K 195) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 13) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 13))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc12 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 hXg)
  rw [cgc12, cgc13, cgc14]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 196) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 4) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 5) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 6) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 6))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 6) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 5))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 4))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 6))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8)))) ((K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 6) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 6))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 9 at index n = 12**: 196 c_12 c_14 ≤ 195 c_13² -/
theorem prod_lc12 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 9) :
    O.le (K.mul (LibRing.castN K 196) (K.mul (cgc K X X 12) (cgc K X X 14))) (K.mul (LibRing.castN K 195) (K.mul (cgc K X X 13) (cgc K X X 13))) := by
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
                    | nil => exact lit12 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 hXg
                    | cons y9 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))

end LCL9

#print axioms LCL9.cert12
#print axioms LCL9.lc12
#print axioms LCL9.lit12
#print axioms LCL9.prod_lc12
