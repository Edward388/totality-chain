/- ym/LCL7n11 — index n = 11 of ym/LCL7 (see that file's header). -/
import ym.LCL7b

namespace LCL7

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T11 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 168) (K.mul (K.mul (Y 6) (Y 6)) (K.mul (Y 6) (Y 6)))) (K.mul (LibRing.castN K 169) (K.mul (K.add (K.mul (Y 5) (Y 6)) (K.mul (Y 6) (Y 5))) K.zero)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert11 (Y : Nat → R) (h5 : Y 7 = K.zero) (h6 : Y 8 = K.zero) : T11 K Y = (K.mul (LibRing.castN K 168) (K.mul (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 7))) (LibRing.sub K (K.mul (K.add (Y 6) (Y 8)) (Y 6)) (K.mul (K.add (Y 5) (Y 7)) (Y 7))))) := by
  rw [show T11 K Y = (LibRing.sub K (K.mul (LibRing.castN K 168) (K.mul (K.mul (Y 6) (Y 6)) (K.mul (Y 6) (Y 6)))) (K.mul (LibRing.castN K 169) (K.mul (K.add (K.mul (Y 5) (Y 6)) (K.mul (Y 6) (Y 5))) K.zero))) from rfl, h5, h6]
  ring_z

theorem lc11 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 7 = K.zero) (h6 : Y 8 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T11 K Y) := by
  rw [cert11 K Y h5 h6]
  exact (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 168) (O.mul_nonneg _ _ (hD 6 1) (hD 6 1)))

set_option maxHeartbeats 0 in
theorem lit11 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6]) :
    O.le (K.mul (LibRing.castN K 169) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6] [y0, y1, y2, y3, y4, y5, y6] 11) (cgc K [y0, y1, y2, y3, y4, y5, y6] [y0, y1, y2, y3, y4, y5, y6] 13))) (K.mul (LibRing.castN K 168) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6] [y0, y1, y2, y3, y4, y5, y6] 12) (cgc K [y0, y1, y2, y3, y4, y5, y6] [y0, y1, y2, y3, y4, y5, y6] 12))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc11 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 hXg)
  rw [cgc11, cgc12, cgc13]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 169) (K.mul ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 5) (co K [y0, y1, y2, y3, y4, y5, y6] 6)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6] 6) (co K [y0, y1, y2, y3, y4, y5, y6] 5)))) (K.zero))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 7 at index n = 11**: 169 c_11 c_13 ≤ 168 c_12² -/
theorem prod_lc11 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 7) :
    O.le (K.mul (LibRing.castN K 169) (K.mul (cgc K X X 11) (cgc K X X 13))) (K.mul (LibRing.castN K 168) (K.mul (cgc K X X 12) (cgc K X X 12))) := by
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
                | nil => exact lit11 K O F y0 y1 y2 y3 y4 y5 y6 hXg
                | cons y7 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX)))))))

end LCL7

#print axioms LCL7.cert11
#print axioms LCL7.lc11
#print axioms LCL7.lit11
#print axioms LCL7.prod_lc11
