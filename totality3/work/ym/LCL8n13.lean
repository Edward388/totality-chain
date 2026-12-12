/- ym/LCL8n13 — index n = 13 of ym/LCL8 (see that file's header). -/
import ym.LCL8b

namespace LCL8

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T13 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 224) (K.mul (K.mul (Y 7) (Y 7)) (K.mul (Y 7) (Y 7)))) (K.mul (LibRing.castN K 225) (K.mul (K.add (K.mul (Y 6) (Y 7)) (K.mul (Y 7) (Y 6))) K.zero)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert13 (Y : Nat → R) (h5 : Y 8 = K.zero) (h6 : Y 9 = K.zero) : T13 K Y = (K.mul (LibRing.castN K 224) (K.mul (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 8))) (LibRing.sub K (K.mul (K.add (Y 7) (Y 9)) (Y 7)) (K.mul (K.add (Y 6) (Y 8)) (Y 8))))) := by
  rw [show T13 K Y = (LibRing.sub K (K.mul (LibRing.castN K 224) (K.mul (K.mul (Y 7) (Y 7)) (K.mul (Y 7) (Y 7)))) (K.mul (LibRing.castN K 225) (K.mul (K.add (K.mul (Y 6) (Y 7)) (K.mul (Y 7) (Y 6))) K.zero))) from rfl, h5, h6]
  ring_z

theorem lc13 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 8 = K.zero) (h6 : Y 9 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T13 K Y) := by
  rw [cert13 K Y h5 h6]
  exact (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 224) (O.mul_nonneg _ _ (hD 7 1) (hD 7 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit13 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7]) :
    O.le (K.mul (LibRing.castN K 225) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7] [y0, y1, y2, y3, y4, y5, y6, y7] 13) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7] [y0, y1, y2, y3, y4, y5, y6, y7] 15))) (K.mul (LibRing.castN K 224) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7] [y0, y1, y2, y3, y4, y5, y6, y7] 14) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7] [y0, y1, y2, y3, y4, y5, y6, y7] 14))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc13 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 hXg)
  rw [cgc13, cgc14, cgc15]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 225) (K.mul ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7] 6) (co K [y0, y1, y2, y3, y4, y5, y6, y7] 7)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7] 7) (co K [y0, y1, y2, y3, y4, y5, y6, y7] 6)))) (K.zero))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 8 at index n = 13**: 225 c_13 c_15 ≤ 224 c_14² -/
theorem prod_lc13 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 8) :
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
                  | nil => exact lit13 K O F y0 y1 y2 y3 y4 y5 y6 y7 hXg
                  | cons y8 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))))

end LCL8

#print axioms LCL8.cert13
#print axioms LCL8.lc13
#print axioms LCL8.lit13
#print axioms LCL8.prod_lc13
