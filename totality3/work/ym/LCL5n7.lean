/- ym/LCL5n7 — index n = 7 of ym/LCL5 (see that file's header). -/
import ym.LCL5b

namespace LCL5

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T7 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 80) (K.mul (K.mul (Y 4) (Y 4)) (K.mul (Y 4) (Y 4)))) (K.mul (LibRing.castN K 81) (K.mul (K.add (K.mul (Y 3) (Y 4)) (K.mul (Y 4) (Y 3))) K.zero)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert7 (Y : Nat → R) (h5 : Y 5 = K.zero) (h6 : Y 6 = K.zero) : T7 K Y = (K.mul (LibRing.castN K 80) (K.mul (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5))) (LibRing.sub K (K.mul (K.add (Y 4) (Y 6)) (Y 4)) (K.mul (K.add (Y 3) (Y 5)) (Y 5))))) := by
  rw [show T7 K Y = (LibRing.sub K (K.mul (LibRing.castN K 80) (K.mul (K.mul (Y 4) (Y 4)) (K.mul (Y 4) (Y 4)))) (K.mul (LibRing.castN K 81) (K.mul (K.add (K.mul (Y 3) (Y 4)) (K.mul (Y 4) (Y 3))) K.zero))) from rfl, h5, h6]
  lib_ring

theorem lc7 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 5 = K.zero) (h6 : Y 6 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T7 K Y) := by
  rw [cert7 K Y h5 h6]
  exact (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 80) (O.mul_nonneg _ _ (hD 4 1) (hD 4 1)))

set_option maxHeartbeats 0 in
theorem lit7 (F : OField.OF K O) (y0 y1 y2 y3 y4 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4]) :
    O.le (K.mul (LibRing.castN K 81) (K.mul (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 7) (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 9))) (K.mul (LibRing.castN K 80) (K.mul (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 8) (cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 8))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc7 K O h1 (co K [y0, y1, y2, y3, y4]) rfl rfl (minors K O F y0 y1 y2 y3 y4 hXg)
  rw [cgc7, cgc8, cgc9]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 81) (K.mul ((K.add (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 4)) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 3)))) (K.zero))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; lib_ring
  · show K.add (LibRing.sub K _ _) _ = _; lib_ring

/-- **(A) for v-good lists of length 5 at index n = 7**: 81 c_7 c_9 ≤ 80 c_8² -/
theorem prod_lc7 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 5) :
    O.le (K.mul (LibRing.castN K 81) (K.mul (cgc K X X 7) (cgc K X X 9))) (K.mul (LibRing.castN K 80) (K.mul (cgc K X X 8) (cgc K X X 8))) := by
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
            | nil => exact lit7 K O F y0 y1 y2 y3 y4 hXg
            | cons y5 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))

end LCL5

#print axioms LCL5.cert7
#print axioms LCL5.lc7
#print axioms LCL5.lit7
#print axioms LCL5.prod_lc7
