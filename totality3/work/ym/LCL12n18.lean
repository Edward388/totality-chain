/- ym/LCL12n18 — index n = 18 of ym/LCL12 (see that file's header). -/
import ym.LCL12b

namespace LCL12

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T18 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 399) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 8) (Y 11)) (K.mul (Y 9) (Y 10))) (K.mul (Y 10) (Y 9))) (K.mul (Y 10) (Y 11))) (K.mul (Y 11) (Y 8))) (K.mul (Y 11) (Y 10))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 8) (Y 11)) (K.mul (Y 9) (Y 10))) (K.mul (Y 10) (Y 9))) (K.mul (Y 10) (Y 11))) (K.mul (Y 11) (Y 8))) (K.mul (Y 11) (Y 10))))) (K.mul (LibRing.castN K 400) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 7) (Y 11)) (K.mul (Y 8) (Y 10))) (K.mul (Y 9) (Y 9))) (K.mul (Y 9) (Y 11))) (K.mul (Y 10) (Y 8))) (K.mul (Y 10) (Y 10))) (K.mul (Y 11) (Y 7))) (K.mul (Y 11) (Y 9))) (K.mul (Y 11) (Y 11))) (K.add (K.add (K.add (K.mul (Y 9) (Y 11)) (K.mul (Y 10) (Y 10))) (K.mul (Y 11) (Y 9))) (K.mul (Y 11) (Y 11))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert18 (Y : Nat → R) (h5 : Y 12 = K.zero) (h6 : Y 13 = K.zero) : T18 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 816) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12))))) (K.mul (LibRing.castN K 800) (K.mul (LibRing.sub K (K.mul (K.add (Y 9) (Y 11)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 10))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 12)))))) (K.mul (LibRing.castN K 784) (K.mul (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 11))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 12)))))) (K.mul (LibRing.castN K 800) (K.mul (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 11))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12)))))) (K.mul (LibRing.castN K 384) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 12)))))) (K.mul (LibRing.castN K 768) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 12)))))) (K.mul (LibRing.castN K 800) (K.mul (LibRing.sub K (K.mul (K.add (Y 9) (Y 11)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 10))) (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 11)))))) (K.mul (LibRing.castN K 396) (K.mul (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 11))) (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 11)))))) (K.mul (LibRing.castN K 2384) (K.mul (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 11))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 12)))))) (K.mul (LibRing.castN K 800) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 12)))))) (K.mul (LibRing.castN K 400) (K.mul (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 11))) (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 11)))))) (K.mul (LibRing.castN K 800) (K.mul (LibRing.sub K (K.mul (K.add (Y 10) (Y 12)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 11))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12)))))) (K.mul (LibRing.castN K 1984) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 10)) (K.mul (K.add (Y 9) (Y 11)) (Y 12)))))) := by
  rw [show T18 K Y = (LibRing.sub K (K.mul (LibRing.castN K 399) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 8) (Y 11)) (K.mul (Y 9) (Y 10))) (K.mul (Y 10) (Y 9))) (K.mul (Y 10) (Y 11))) (K.mul (Y 11) (Y 8))) (K.mul (Y 11) (Y 10))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 8) (Y 11)) (K.mul (Y 9) (Y 10))) (K.mul (Y 10) (Y 9))) (K.mul (Y 10) (Y 11))) (K.mul (Y 11) (Y 8))) (K.mul (Y 11) (Y 10))))) (K.mul (LibRing.castN K 400) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 7) (Y 11)) (K.mul (Y 8) (Y 10))) (K.mul (Y 9) (Y 9))) (K.mul (Y 9) (Y 11))) (K.mul (Y 10) (Y 8))) (K.mul (Y 10) (Y 10))) (K.mul (Y 11) (Y 7))) (K.mul (Y 11) (Y 9))) (K.mul (Y 11) (Y 11))) (K.add (K.add (K.add (K.mul (Y 9) (Y 11)) (K.mul (Y 10) (Y 10))) (K.mul (Y 11) (Y 9))) (K.mul (Y 11) (Y 11)))))) from rfl, h5, h6]
  ring_z

set_option maxRecDepth 2000000 in
theorem lc18 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 12 = K.zero) (h6 : Y 13 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T18 K Y) := by
  rw [cert18 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 816) (O.mul_nonneg _ _ (hD 8 1) (hD 11 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 800) (O.mul_nonneg _ _ (hD 8 2) (hD 10 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 784) (O.mul_nonneg _ _ (hD 8 3) (hD 9 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 800) (O.mul_nonneg _ _ (hD 8 3) (hD 11 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 384) (O.mul_nonneg _ _ (hD 8 4) (hD 8 4)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 768) (O.mul_nonneg _ _ (hD 8 4) (hD 10 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 800) (O.mul_nonneg _ _ (hD 9 1) (hD 10 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 396) (O.mul_nonneg _ _ (hD 9 2) (hD 9 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2384) (O.mul_nonneg _ _ (hD 9 2) (hD 10 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 800) (O.mul_nonneg _ _ (hD 9 3) (hD 9 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 400) (O.mul_nonneg _ _ (hD 10 1) (hD 10 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 800) (O.mul_nonneg _ _ (hD 10 1) (hD 11 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1984) (O.mul_nonneg _ _ (hD 10 2) (hD 10 2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit18 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11]) :
    O.le (K.mul (LibRing.castN K 400) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 18) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 20))) (K.mul (LibRing.castN K 399) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 19) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 19))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc18 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 hXg)
  rw [cgc18, cgc19, cgc20]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 400) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 10))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 9) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 9))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 9) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 8))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 10))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 7))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 9))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11)))) ((K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 9) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 10))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 9))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 12 at index n = 18**: 400 c_18 c_20 ≤ 399 c_19² -/
theorem prod_lc18 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 12) :
    O.le (K.mul (LibRing.castN K 400) (K.mul (cgc K X X 18) (cgc K X X 20))) (K.mul (LibRing.castN K 399) (K.mul (cgc K X X 19) (cgc K X X 19))) := by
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
                          | nil => exact lit18 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 hXg
                          | cons y12 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))))))))

end LCL12

#print axioms LCL12.cert18
#print axioms LCL12.lc18
#print axioms LCL12.lit18
#print axioms LCL12.prod_lc18
