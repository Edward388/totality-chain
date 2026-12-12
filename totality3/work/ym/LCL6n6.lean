/- ym/LCL6n6 — index n = 6 of ym/LCL6 (see that file's header). -/
import ym.LCL6b

namespace LCL6

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T6 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 63) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 2) (Y 5)) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 3))) (K.mul (Y 4) (Y 5))) (K.mul (Y 5) (Y 2))) (K.mul (Y 5) (Y 4))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 2) (Y 5)) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 3))) (K.mul (Y 4) (Y 5))) (K.mul (Y 5) (Y 2))) (K.mul (Y 5) (Y 4))))) (K.mul (LibRing.castN K 64) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 1) (Y 5)) (K.mul (Y 2) (Y 4))) (K.mul (Y 3) (Y 3))) (K.mul (Y 3) (Y 5))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4))) (K.mul (Y 5) (Y 1))) (K.mul (Y 5) (Y 3))) (K.mul (Y 5) (Y 5))) (K.add (K.add (K.add (K.mul (Y 3) (Y 5)) (K.mul (Y 4) (Y 4))) (K.mul (Y 5) (Y 3))) (K.mul (Y 5) (Y 5))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert6 (Y : Nat → R) (h5 : Y 6 = K.zero) (h6 : Y 7 = K.zero) : T6 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 48) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 0)) (K.mul (K.add K.zero (Y 1)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 6))))) (K.mul (LibRing.castN K 48) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 6)))))) (K.mul (LibRing.castN K 64) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5)))))) (K.mul (LibRing.castN K 64) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 6)))))) (K.mul (LibRing.castN K 192) (K.mul (LibRing.sub K (K.mul (K.add (Y 2) (Y 4)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 3))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 6)))))) (K.mul (LibRing.castN K 240) (K.mul (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 4))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 6)))))) (K.mul (LibRing.castN K 128) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 6)))))) (K.mul (LibRing.castN K 96) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 2)) (K.mul (K.add (Y 1) (Y 3)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 6)))))) (K.mul (LibRing.castN K 128) (K.mul (LibRing.sub K (K.mul (K.add (Y 3) (Y 5)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 4))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5)))))) (K.mul (LibRing.castN K 60) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5)))))) (K.mul (LibRing.castN K 480) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 6)))))) (K.mul (LibRing.castN K 64) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 3)) (K.mul (K.add (Y 2) (Y 4)) (Y 6)))))) (K.mul (LibRing.castN K 64) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5)))))) (K.mul (LibRing.castN K 128) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 6)))))) (K.mul (LibRing.castN K 416) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 6)))))) := by
  rw [show T6 K Y = (LibRing.sub K (K.mul (LibRing.castN K 63) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 2) (Y 5)) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 3))) (K.mul (Y 4) (Y 5))) (K.mul (Y 5) (Y 2))) (K.mul (Y 5) (Y 4))) (K.add (K.add (K.add (K.add (K.add (K.mul (Y 2) (Y 5)) (K.mul (Y 3) (Y 4))) (K.mul (Y 4) (Y 3))) (K.mul (Y 4) (Y 5))) (K.mul (Y 5) (Y 2))) (K.mul (Y 5) (Y 4))))) (K.mul (LibRing.castN K 64) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (Y 1) (Y 5)) (K.mul (Y 2) (Y 4))) (K.mul (Y 3) (Y 3))) (K.mul (Y 3) (Y 5))) (K.mul (Y 4) (Y 2))) (K.mul (Y 4) (Y 4))) (K.mul (Y 5) (Y 1))) (K.mul (Y 5) (Y 3))) (K.mul (Y 5) (Y 5))) (K.add (K.add (K.add (K.mul (Y 3) (Y 5)) (K.mul (Y 4) (Y 4))) (K.mul (Y 5) (Y 3))) (K.mul (Y 5) (Y 5)))))) from rfl, h5, h6]
  ring_z

theorem lc6 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 6 = K.zero) (h6 : Y 7 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T6 K Y) := by
  rw [cert6 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 48) (O.mul_nonneg _ _ (hD 0 6) (hD 4 2))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 48) (O.mul_nonneg _ _ (hD 1 4) (hD 4 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 64) (O.mul_nonneg _ _ (hD 1 5) (hD 4 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 64) (O.mul_nonneg _ _ (hD 1 5) (hD 5 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 192) (O.mul_nonneg _ _ (hD 2 1) (hD 5 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 240) (O.mul_nonneg _ _ (hD 2 2) (hD 4 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 128) (O.mul_nonneg _ _ (hD 2 3) (hD 5 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 96) (O.mul_nonneg _ _ (hD 2 4) (hD 4 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 128) (O.mul_nonneg _ _ (hD 3 1) (hD 4 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 60) (O.mul_nonneg _ _ (hD 3 2) (hD 3 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 480) (O.mul_nonneg _ _ (hD 3 2) (hD 4 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 64) (O.mul_nonneg _ _ (hD 3 3) (hD 3 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 64) (O.mul_nonneg _ _ (hD 4 1) (hD 4 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 128) (O.mul_nonneg _ _ (hD 4 1) (hD 5 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 416) (O.mul_nonneg _ _ (hD 4 2) (hD 4 2))))

set_option maxHeartbeats 0 in
theorem lit6 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5]) :
    O.le (K.mul (LibRing.castN K 64) (K.mul (cgc K [y0, y1, y2, y3, y4, y5] [y0, y1, y2, y3, y4, y5] 6) (cgc K [y0, y1, y2, y3, y4, y5] [y0, y1, y2, y3, y4, y5] 8))) (K.mul (LibRing.castN K 63) (K.mul (cgc K [y0, y1, y2, y3, y4, y5] [y0, y1, y2, y3, y4, y5] 7) (cgc K [y0, y1, y2, y3, y4, y5] [y0, y1, y2, y3, y4, y5] 7))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc6 K O h1 (co K [y0, y1, y2, y3, y4, y5]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 hXg)
  rw [cgc6, cgc7, cgc8]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 64) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5] 1) (co K [y0, y1, y2, y3, y4, y5] 5)) (K.mul (co K [y0, y1, y2, y3, y4, y5] 2) (co K [y0, y1, y2, y3, y4, y5] 4))) (K.mul (co K [y0, y1, y2, y3, y4, y5] 3) (co K [y0, y1, y2, y3, y4, y5] 3))) (K.mul (co K [y0, y1, y2, y3, y4, y5] 3) (co K [y0, y1, y2, y3, y4, y5] 5))) (K.mul (co K [y0, y1, y2, y3, y4, y5] 4) (co K [y0, y1, y2, y3, y4, y5] 2))) (K.mul (co K [y0, y1, y2, y3, y4, y5] 4) (co K [y0, y1, y2, y3, y4, y5] 4))) (K.mul (co K [y0, y1, y2, y3, y4, y5] 5) (co K [y0, y1, y2, y3, y4, y5] 1))) (K.mul (co K [y0, y1, y2, y3, y4, y5] 5) (co K [y0, y1, y2, y3, y4, y5] 3))) (K.mul (co K [y0, y1, y2, y3, y4, y5] 5) (co K [y0, y1, y2, y3, y4, y5] 5)))) ((K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5] 3) (co K [y0, y1, y2, y3, y4, y5] 5)) (K.mul (co K [y0, y1, y2, y3, y4, y5] 4) (co K [y0, y1, y2, y3, y4, y5] 4))) (K.mul (co K [y0, y1, y2, y3, y4, y5] 5) (co K [y0, y1, y2, y3, y4, y5] 3))) (K.mul (co K [y0, y1, y2, y3, y4, y5] 5) (co K [y0, y1, y2, y3, y4, y5] 5)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 6 at index n = 6**: 64 c_6 c_8 ≤ 63 c_7² -/
theorem prod_lc6 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 6) :
    O.le (K.mul (LibRing.castN K 64) (K.mul (cgc K X X 6) (cgc K X X 8))) (K.mul (LibRing.castN K 63) (K.mul (cgc K X X 7) (cgc K X X 7))) := by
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
              | nil => exact lit6 K O F y0 y1 y2 y3 y4 y5 hXg
              | cons y6 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))

end LCL6

#print axioms LCL6.cert6
#print axioms LCL6.lc6
#print axioms LCL6.lit6
#print axioms LCL6.prod_lc6
