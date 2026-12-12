/- ym/LCL5n4 — index n = 4 of ym/LCL5 (see that file's header). -/
import ym.LCL5b

namespace LCL5

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T4 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 35) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 1) (Y 4)) (K.mul (Y 2) (Y 3))) (K.mul (Y 3) (Y 2))) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 1))) (K.mul (Y 4) (Y 3))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 1) (Y 4)) (K.mul (Y 2) (Y 3))) (K.mul (Y 3) (Y 2))) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 1))) (K.mul (Y 4) (Y 3))))) (K.mul (LibRing.castN K 36) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 0) (Y 4)) (K.mul (Y 1) (Y 3))) (K.mul (Y 2) (Y 2))) (K.mul (Y 2) (Y 4))) (K.mul (Y 3) (Y 1))) (K.mul (Y 3) (Y 3))) (K.mul (Y 4) (Y 0))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4))) (K.add (K.add (K.add (K.mul (Y 2) (Y 4)) (K.mul (Y 3) (Y 3))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert4 (Y : Nat → R) (h5 : Y 5 = K.zero) (h6 : Y 6 = K.zero) : T4 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 20) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 0)) (K.mul (K.add K.zero (Y 1)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 5))))) (K.mul (LibRing.castN K 164) (K.mul (LibRing.sub K (K.mul (K.add (Y 1) (Y 3)) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 2))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5)))))) (K.mul (LibRing.castN K 72) (K.mul (LibRing.sub K (K.mul (K.add (Y 2) (Y 4)) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 3))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5)))))) (K.mul (LibRing.castN K 72) (K.mul (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 4))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5)))))) (K.mul (LibRing.castN K 56) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 4)))))) (K.mul (LibRing.castN K 20) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5)))))) (K.mul (LibRing.castN K 72) (K.mul (LibRing.sub K (K.mul (K.add (Y 2) (Y 4)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 3))) (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 4)))))) (K.mul (LibRing.castN K 32) (K.mul (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 4))) (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 4)))))) (K.mul (LibRing.castN K 200) (K.mul (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 4))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5)))))) (K.mul (LibRing.castN K 92) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 5)))))) (K.mul (LibRing.castN K 36) (K.mul (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 4))) (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 4)))))) (K.mul (LibRing.castN K 72) (K.mul (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 4))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5)))))) (K.mul (LibRing.castN K 164) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5)))))) := by
  rw [show T4 K Y = (LibRing.sub K (K.mul (LibRing.castN K 35) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 1) (Y 4)) (K.mul (Y 2) (Y 3))) (K.mul (Y 3) (Y 2))) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 1))) (K.mul (Y 4) (Y 3))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 1) (Y 4)) (K.mul (Y 2) (Y 3))) (K.mul (Y 3) (Y 2))) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 1))) (K.mul (Y 4) (Y 3))))) (K.mul (LibRing.castN K 36) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 0) (Y 4)) (K.mul (Y 1) (Y 3))) (K.mul (Y 2) (Y 2))) (K.mul (Y 2) (Y 4))) (K.mul (Y 3) (Y 1))) (K.mul (Y 3) (Y 3))) (K.mul (Y 4) (Y 0))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4))) (K.add (K.add (K.add (K.mul (Y 2) (Y 4)) (K.mul (Y 3) (Y 3))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4)))))) from rfl, h5, h6]
  lib_ring

theorem lc4 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 5 = K.zero) (h6 : Y 6 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T4 K Y) := by
  rw [cert4 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 20) (O.mul_nonneg _ _ (hD 0 5) (hD 2 3))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 164) (O.mul_nonneg _ _ (hD 1 1) (hD 4 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 72) (O.mul_nonneg _ _ (hD 1 2) (hD 3 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 72) (O.mul_nonneg _ _ (hD 1 3) (hD 4 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 56) (O.mul_nonneg _ _ (hD 1 4) (hD 2 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 20) (O.mul_nonneg _ _ (hD 1 4) (hD 3 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 72) (O.mul_nonneg _ _ (hD 2 1) (hD 3 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 32) (O.mul_nonneg _ _ (hD 2 2) (hD 2 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 200) (O.mul_nonneg _ _ (hD 2 2) (hD 3 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 92) (O.mul_nonneg _ _ (hD 2 3) (hD 2 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 36) (O.mul_nonneg _ _ (hD 3 1) (hD 3 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 72) (O.mul_nonneg _ _ (hD 3 1) (hD 4 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 164) (O.mul_nonneg _ _ (hD 3 2) (hD 3 2))))

set_option maxHeartbeats 0 in
theorem lit4 (F : OField.OF K O) (y0 y1 y2 y3 y4 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4]) :
    O.le (K.mul (LibRing.castN K 36) (K.mul (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 4) (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 6))) (K.mul (LibRing.castN K 35) (K.mul (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 5) (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 5))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc4 K O h1 (co K [y0, y1, y2, y3, y4]) rfl rfl (minors K O F y0 y1 y2 y3 y4 hXg)
  rw [cgc4, cgc5, cgc6]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 36) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 0) (co K [y0, y1, y2, y3, y4] 4)) (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 4))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 0))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 4)))) ((K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 4)) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 4)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; lib_ring
  · show K.add (LibRing.sub K _ _) _ = _; lib_ring

/-- **(A) for v-good lists of length 5 at index n = 4**: 36 c_4 c_6 ≤ 35 c_5² -/
theorem prod_lc4 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 5) :
    O.le (K.mul (LibRing.castN K 36) (K.mul (cgc K X X 4) (cgc K X X 6))) (K.mul (LibRing.castN K 35) (K.mul (cgc K X X 5) (cgc K X X 5))) := by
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
            | nil => exact lit4 K O F y0 y1 y2 y3 y4 hXg
            | cons y5 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))

end LCL5

#print axioms LCL5.cert4
#print axioms LCL5.lc4
#print axioms LCL5.lit4
#print axioms LCL5.prod_lc4
