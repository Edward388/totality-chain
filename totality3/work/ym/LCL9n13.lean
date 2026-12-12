/- ym/LCL9n13 — index n = 13 of ym/LCL9 (see that file's header). -/
import ym.LCL9b

namespace LCL9

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T13 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 224) (K.mul (K.add (K.add (K.add (K.mul (Y 6) (Y 8)) (K.mul (Y 7) (Y 7))) (K.mul (Y 8) (Y 6))) (K.mul (Y 8) (Y 8))) (K.add (K.add (K.add (K.mul (Y 6) (Y 8)) (K.mul (Y 7) (Y 7))) (K.mul (Y 8) (Y 6))) (K.mul (Y 8) (Y 8))))) (K.mul (LibRing.castN K 225) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 5) (Y 8)) (K.mul (Y 6) (Y 7))) (K.mul (Y 7) (Y 6))) (K.mul (Y 7) (Y 8))) (K.mul (Y 8) (Y 5))) (K.mul (Y 8) (Y 7))) (K.add (K.mul (Y 7) (Y 8)) (K.mul (Y 8) (Y 7))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert13 (Y : Nat → R) (h5 : Y 9 = K.zero) (h6 : Y 10 = K.zero) : T13 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 456) (K.mul (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 7))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9))))) (K.mul (LibRing.castN K 444) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 9)))))) (K.mul (LibRing.castN K 216) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 9)))))) (K.mul (LibRing.castN K 224) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 8)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9)))))) (K.mul (LibRing.castN K 888) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 9)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9)))))) := by
  rw [show T13 K Y = (LibRing.sub K (K.mul (LibRing.castN K 224) (K.mul (K.add (K.add (K.add (K.mul (Y 6) (Y 8)) (K.mul (Y 7) (Y 7))) (K.mul (Y 8) (Y 6))) (K.mul (Y 8) (Y 8))) (K.add (K.add (K.add (K.mul (Y 6) (Y 8)) (K.mul (Y 7) (Y 7))) (K.mul (Y 8) (Y 6))) (K.mul (Y 8) (Y 8))))) (K.mul (LibRing.castN K 225) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 5) (Y 8)) (K.mul (Y 6) (Y 7))) (K.mul (Y 7) (Y 6))) (K.mul (Y 7) (Y 8))) (K.mul (Y 8) (Y 5))) (K.mul (Y 8) (Y 7))) (K.add (K.mul (Y 7) (Y 8)) (K.mul (Y 8) (Y 7)))))) from rfl, h5, h6]
  ring_z

theorem lc13 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 9 = K.zero) (h6 : Y 10 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T13 K Y) := by
  rw [cert13 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 456) (O.mul_nonneg _ _ (hD 6 1) (hD 8 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 444) (O.mul_nonneg _ _ (hD 6 2) (hD 7 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 216) (O.mul_nonneg _ _ (hD 6 3) (hD 6 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 224) (O.mul_nonneg _ _ (hD 7 1) (hD 7 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 7 1) (hD 8 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 888) (O.mul_nonneg _ _ (hD 7 2) (hD 7 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 8 1) (hD 8 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit13 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8]) :
    O.le (K.mul (LibRing.castN K 225) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 13) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 15))) (K.mul (LibRing.castN K 224) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 14) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 14))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc13 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 hXg)
  rw [cgc13, cgc14, cgc15]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 225) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 5) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 6) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 6))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 5))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7)))) ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 9 at index n = 13**: 225 c_13 c_15 ≤ 224 c_14² -/
theorem prod_lc13 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 9) :
    O.le (K.mul (LibRing.castN K 225) (K.mul (cgc K X X 13) (cgc K X X 15))) (K.mul (LibRing.castN K 224) (K.mul (cgc K X X 14) (cgc K X X 14))) := by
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
                    | nil => exact lit13 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 hXg
                    | cons y9 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))

end LCL9

#print axioms LCL9.cert13
#print axioms LCL9.lc13
#print axioms LCL9.lit13
#print axioms LCL9.prod_lc13
