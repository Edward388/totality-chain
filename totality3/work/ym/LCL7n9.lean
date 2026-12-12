/- ym/LCL7n9 — index n = 9 of ym/LCL7 (see that file's header). -/
import ym.LCL7b

namespace LCL7

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T9 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 120) (K.mul (K.add (K.add (K.add (K.mul (Y 4) (Y 6)) (K.mul (Y 5) (Y 5))) (K.mul (Y 6) (Y 4))) (K.mul (Y 6) (Y 6))) (K.add (K.add (K.add (K.mul (Y 4) (Y 6)) (K.mul (Y 5) (Y 5))) (K.mul (Y 6) (Y 4))) (K.mul (Y 6) (Y 6))))) (K.mul (LibRing.castN K 121) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 3) (Y 6)) (K.mul (Y 4) (Y 5))) (K.mul (Y 5) (Y 4))) (K.mul (Y 5) (Y 6))) (K.mul (Y 6) (Y 3))) (K.mul (Y 6) (Y 5))) (K.add (K.mul (Y 5) (Y 6)) (K.mul (Y 6) (Y 5))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert9 (Y : Nat → R) (h5 : Y 7 = K.zero) (h6 : Y 8 = K.zero) : T9 K Y = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 248) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 7))))) (K.mul (LibRing.castN K 236) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 7)))))) (K.mul (LibRing.castN K 112) (K.mul (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 7))) (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 7)))))) (K.mul (LibRing.castN K 120) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 6)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 5) (Y 7)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 6))) (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 7)))))) (K.mul (LibRing.castN K 472) (K.mul (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 7))) (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 5)) (K.mul (K.add (Y 4) (Y 6)) (Y 7)))))) (K.mul (LibRing.castN K 8) (K.mul (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 7))) (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 7)))))) := by
  rw [show T9 K Y = (LibRing.sub K (K.mul (LibRing.castN K 120) (K.mul (K.add (K.add (K.add (K.mul (Y 4) (Y 6)) (K.mul (Y 5) (Y 5))) (K.mul (Y 6) (Y 4))) (K.mul (Y 6) (Y 6))) (K.add (K.add (K.add (K.mul (Y 4) (Y 6)) (K.mul (Y 5) (Y 5))) (K.mul (Y 6) (Y 4))) (K.mul (Y 6) (Y 6))))) (K.mul (LibRing.castN K 121) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul (Y 3) (Y 6)) (K.mul (Y 4) (Y 5))) (K.mul (Y 5) (Y 4))) (K.mul (Y 5) (Y 6))) (K.mul (Y 6) (Y 3))) (K.mul (Y 6) (Y 5))) (K.add (K.mul (Y 5) (Y 6)) (K.mul (Y 6) (Y 5)))))) from rfl, h5, h6]
  ring_z

theorem lc9 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 7 = K.zero) (h6 : Y 8 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T9 K Y) := by
  rw [cert9 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 248) (O.mul_nonneg _ _ (hD 4 1) (hD 6 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 236) (O.mul_nonneg _ _ (hD 4 2) (hD 5 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 112) (O.mul_nonneg _ _ (hD 4 3) (hD 4 3)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 120) (O.mul_nonneg _ _ (hD 5 1) (hD 5 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 5 1) (hD 6 1)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 472) (O.mul_nonneg _ _ (hD 5 2) (hD 5 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (hD 6 1) (hD 6 1))))

set_option maxHeartbeats 0 in
theorem lit9 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6]) :
    O.le (K.mul (LibRing.castN K 121) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6] [y0, y1, y2, y3, y4, y5, y6] 9) (cgc K [y0, y1, y2, y3, y4, y5, y6] [y0, y1, y2, y3, y4, y5, y6] 11))) (K.mul (LibRing.castN K 120) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6] [y0, y1, y2, y3, y4, y5, y6] 10) (cgc K [y0, y1, y2, y3, y4, y5, y6] [y0, y1, y2, y3, y4, y5, y6] 10))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc9 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 hXg)
  rw [cgc9, cgc10, cgc11]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 121) (K.mul ((K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 3) (co K [y0, y1, y2, y3, y4, y5, y6] 6)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 4) (co K [y0, y1, y2, y3, y4, y5, y6] 5))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 5) (co K [y0, y1, y2, y3, y4, y5, y6] 4))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 5) (co K [y0, y1, y2, y3, y4, y5, y6] 6))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 6) (co K [y0, y1, y2, y3, y4, y5, y6] 3))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 6) (co K [y0, y1, y2, y3, y4, y5, y6] 5)))) ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 5) (co K [y0, y1, y2, y3, y4, y5, y6] 6)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 6) (co K [y0, y1, y2, y3, y4, y5, y6] 5)))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 7 at index n = 9**: 121 c_9 c_11 ≤ 120 c_10² -/
theorem prod_lc9 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 7) :
    O.le (K.mul (LibRing.castN K 121) (K.mul (cgc K X X 9) (cgc K X X 11))) (K.mul (LibRing.castN K 120) (K.mul (cgc K X X 10) (cgc K X X 10))) := by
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
                | nil => exact lit9 K O F y0 y1 y2 y3 y4 y5 y6 hXg
                | cons y7 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))

end LCL7

#print axioms LCL7.cert9
#print axioms LCL7.lc9
#print axioms LCL7.lit9
#print axioms LCL7.prod_lc9
