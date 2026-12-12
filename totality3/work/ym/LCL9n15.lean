/- ym/LCL9n15 — index n = 15 of ym/LCL9 (see that file's header). -/
import ym.LCL9b

namespace LCL9

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T15 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 288) (K.mul (K.mul (Y 8) (Y 8)) (K.mul (Y 8) (Y 8)))) (K.mul (LibRing.castN K 289) (K.mul (K.add (K.mul (Y 7) (Y 8)) (K.mul (Y 8) (Y 7))) K.zero)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert15 (Y : Nat → R) (h5 : Y 9 = K.zero) (h6 : Y 10 = K.zero) : T15 K Y = (K.mul (LibRing.castN K 288) (K.mul (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9))) (LibRing.sub K (K.mul (K.add (Y 8) (Y 10)) (Y 8)) (K.mul (K.add (Y 7) (Y 9)) (Y 9))))) := by
  rw [show T15 K Y = (LibRing.sub K (K.mul (LibRing.castN K 288) (K.mul (K.mul (Y 8) (Y 8)) (K.mul (Y 8) (Y 8)))) (K.mul (LibRing.castN K 289) (K.mul (K.add (K.mul (Y 7) (Y 8)) (K.mul (Y 8) (Y 7))) K.zero))) from rfl, h5, h6]
  ring_z

theorem lc15 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 9 = K.zero) (h6 : Y 10 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T15 K Y) := by
  rw [cert15 K Y h5 h6]
  exact (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 288) (O.mul_nonneg _ _ (hD 8 1) (hD 8 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit15 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8]) :
    O.le (K.mul (LibRing.castN K 289) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 15) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 17))) (K.mul (LibRing.castN K 288) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 16) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8] [y0, y1, y2, y3, y4, y5, y6, y7, y8] 16))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc15 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 hXg)
  rw [cgc15, cgc16, cgc17]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 289) (K.mul ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 8) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8] 7)))) (K.zero))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 9 at index n = 15**: 289 c_15 c_17 ≤ 288 c_16² -/
theorem prod_lc15 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 9) :
    O.le (K.mul (LibRing.castN K 289) (K.mul (cgc K X X 15) (cgc K X X 17))) (K.mul (LibRing.castN K 288) (K.mul (cgc K X X 16) (cgc K X X 16))) := by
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
                    | nil => exact lit15 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 hXg
                    | cons y9 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))))

end LCL9

#print axioms LCL9.cert15
#print axioms LCL9.lc15
#print axioms LCL9.lit15
#print axioms LCL9.prod_lc15
