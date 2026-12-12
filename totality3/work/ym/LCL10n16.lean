/- ym/LCL10n16 — index n = 16 of ym/LCL10 (see that file's header). -/
import ym.LCL10b

namespace LCL10

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T16 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 323) (K.mul (K.add (K.mul (Y 8) (Y 9)) (K.mul (Y 9) (Y 8))) (K.add (K.mul (Y 8) (Y 9)) (K.mul (Y 9) (Y 8))))) (K.mul (LibRing.castN K 324) (K.mul (K.add (K.add (K.add (K.mul (Y 7) (Y 9)) (K.mul (Y 8) (Y 8))) (K.mul (Y 9) (Y 7))) (K.mul (Y 9) (Y 9))) (K.mul (Y 9) (Y 9)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert16 (Y : Nat → R) (h5 : Y 10 = K.zero) (h6 : Y 11 = K.zero) : T16 K Y = (K.add (K.add (K.mul (LibRing.castN K 648) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 9) (Y 11)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 10))))) (K.mul (LibRing.castN K 320) (K.mul (LibRing.sub K (K.mul (K.add (Y 9) (Y 11)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 10))) (LibRing.sub K (K.mul (K.add (Y 9) (Y 11)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 10)))))) (K.mul (LibRing.castN K 324) (K.mul (LibRing.sub K (K.mul (K.add (Y 9) (Y 11)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 10))) (LibRing.sub K (K.mul (K.add (Y 9) (Y 11)) (Y 9)) (K.mul (K.add (Y 8) (Y 10)) (Y 10)))))) := by
  rw [show T16 K Y = (LibRing.sub K (K.mul (LibRing.castN K 323) (K.mul (K.add (K.mul (Y 8) (Y 9)) (K.mul (Y 9) (Y 8))) (K.add (K.mul (Y 8) (Y 9)) (K.mul (Y 9) (Y 8))))) (K.mul (LibRing.castN K 324) (K.mul (K.add (K.add (K.add (K.mul (Y 7) (Y 9)) (K.mul (Y 8) (Y 8))) (K.mul (Y 9) (Y 7))) (K.mul (Y 9) (Y 9))) (K.mul (Y 9) (Y 9))))) from rfl, h5, h6]
  ring_z

theorem lc16 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 10 = K.zero) (h6 : Y 11 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T16 K Y) := by
  rw [cert16 K Y h5 h6]
  exact (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 648) (O.mul_nonneg _ _ (hD 8 1) (hD 9 1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 320) (O.mul_nonneg _ _ (hD 8 2) (hD 8 2)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 324) (O.mul_nonneg _ _ (hD 9 1) (hD 9 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit16 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9]) :
    O.le (K.mul (LibRing.castN K 324) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 16) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 18))) (K.mul (LibRing.castN K 323) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 17) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 17))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc16 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 hXg)
  rw [cgc16, cgc17, cgc18]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 324) (K.mul ((K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 9)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 8))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 9) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 7))) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 9) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 9)))) ((K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 9) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] 9))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 10 at index n = 16**: 324 c_16 c_18 ≤ 323 c_17² -/
theorem prod_lc16 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 10) :
    O.le (K.mul (LibRing.castN K 324) (K.mul (cgc K X X 16) (cgc K X X 18))) (K.mul (LibRing.castN K 323) (K.mul (cgc K X X 17) (cgc K X X 17))) := by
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
                      | nil => exact lit16 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 hXg
                      | cons y10 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))))))

end LCL10

#print axioms LCL10.cert16
#print axioms LCL10.lc16
#print axioms LCL10.lit16
#print axioms LCL10.prod_lc16
