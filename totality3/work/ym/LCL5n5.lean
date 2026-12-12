/- ym/LCL5n5 — index n = 5 of ym/LCL5 (see that file's header). -/
import ym.LCL5b

namespace LCL5

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T5 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 48) (K.mul (K.add (K.add (K.add (K.mul (Y 2) (Y 4)) (K.mul (Y 3) (Y 3))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4))) (K.add (K.add (K.add (K.mul (Y 2) (Y 4)) (K.mul (Y 3) (Y 3))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4))))) (K.mul (LibRing.castN K 49) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 1) (Y 4)) (K.mul (Y 2) (Y 3))) (K.mul (Y 3) (Y 2))) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 1))) (K.mul (Y 4) (Y 3))) (K.add (K.mul (Y 3) (Y 4)) (K.mul (Y 4) (Y 3))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert5 (Y : Nat → R) (h5 : Y 5 = K.zero) (h6 : Y 6 = K.zero) : T5 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 196) (K.mul (LibRing.sub K (K.mul (K.add (Y 2) (Y 4)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 3))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5))))) (K.mul (LibRing.castN K 40) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 5)))))) (K.mul (LibRing.castN K 92) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 4)))))) (K.mul (LibRing.castN K 48) (K.mul (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 4))) (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 4)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 4))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5)))))) (K.mul (LibRing.castN K 184) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5)))))) := by
  rw [show T5 K Y = (LibRing.sub K (K.mul (LibRing.castN K 48) (K.mul (K.add (K.add (K.add (K.mul (Y 2) (Y 4)) (K.mul (Y 3) (Y 3))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4))) (K.add (K.add (K.add (K.mul (Y 2) (Y 4)) (K.mul (Y 3) (Y 3))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4))))) (K.mul (LibRing.castN K 49) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 1) (Y 4)) (K.mul (Y 2) (Y 3))) (K.mul (Y 3) (Y 2))) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 1))) (K.mul (Y 4) (Y 3))) (K.add (K.mul (Y 3) (Y 4)) (K.mul (Y 4) (Y 3)))))) from rfl, h5, h6]
  lib_ring

theorem lc5 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 5 = K.zero) (h6 : Y 6 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T5 K Y) := by
  rw [cert5 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 196) (O.mul_nonneg _ _ (hD 2 1) (hD 4 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 40) (O.mul_nonneg _ _ (hD 2 3) (hD 2 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 92) (O.mul_nonneg _ _ (hD 2 3) (hD 3 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 48) (O.mul_nonneg _ _ (hD 3 1) (hD 3 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 3 1) (hD 4 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 184) (O.mul_nonneg _ _ (hD 3 2) (hD 3 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 4 1) (hD 4 1))))

set_option maxHeartbeats 0 in
theorem lit5 (F : OField.OF K O) (y0 y1 y2 y3 y4 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4]) :
    O.le (K.mul (LibRing.castN K 49) (K.mul (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 5) (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 7))) (K.mul (LibRing.castN K 48) (K.mul (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 6) (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 6))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc5 K O h1 (co K [y0, y1, y2, y3, y4]) rfl rfl (minors K O F y0 y1 y2 y3 y4 hXg)
  rw [cgc5, cgc6, cgc7]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 49) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 4)) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 4))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 3)))) ((K.add (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 4)) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 3)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; lib_ring
  · show K.add (LibRing.sub K _ _) _ = _; lib_ring

/-- **(A) for v-good lists of length 5 at index n = 5**: 49 c_5 c_7 ≤ 48 c_6² -/
theorem prod_lc5 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 5) :
    O.le (K.mul (LibRing.castN K 49) (K.mul (cgc K X X 5) (cgc K X X 7))) (K.mul (LibRing.castN K 48) (K.mul (cgc K X X 6) (cgc K X X 6))) := by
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
            | nil => exact lit5 K O F y0 y1 y2 y3 y4 hXg
            | cons y5 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))

end LCL5

#print axioms LCL5.cert5
#print axioms LCL5.lc5
#print axioms LCL5.lit5
#print axioms LCL5.prod_lc5
