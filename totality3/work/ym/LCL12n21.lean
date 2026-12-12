/- ym/LCL12n21 — index n = 21 of ym/LCL12 (see that file's header). -/
import ym.LCL12b

namespace LCL12

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T21 (Y : Nat → R) : R := (LibRing.sub K (K.mul (LibRing.castN K 528) (K.mul (K.mul (Y 11) (Y 11)) (K.mul (Y 11) (Y 11)))) (K.mul (LibRing.castN K 529) (K.mul (K.add (K.mul (Y 10) (Y 11)) (K.mul (Y 11) (Y 10))) K.zero)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert21 (Y : Nat → R) (h5 : Y 12 = K.zero) (h6 : Y 13 = K.zero) : T21 K Y = (K.mul (LibRing.castN K 528) (K.mul (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12))) (LibRing.sub K (K.mul (K.add (Y 11) (Y 13)) (Y 11)) (K.mul (K.add (Y 10) (Y 12)) (Y 12))))) := by
  rw [show T21 K Y = (LibRing.sub K (K.mul (LibRing.castN K 528) (K.mul (K.mul (Y 11) (Y 11)) (K.mul (Y 11) (Y 11)))) (K.mul (LibRing.castN K 529) (K.mul (K.add (K.mul (Y 10) (Y 11)) (K.mul (Y 11) (Y 10))) K.zero))) from rfl, h5, h6]
  ring_z

set_option maxRecDepth 2000000 in
theorem lc21 (h1 : O.le K.zero K.one) (Y : Nat → R) (h5 : Y 12 = K.zero) (h6 : Y 13 = K.zero)
    (hD : ∀ u k, O.le K.zero (Dd K Y u (u + k))) : O.le K.zero (T21 K Y) := by
  rw [cert21 K Y h5 h6]
  exact (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 528) (O.mul_nonneg _ _ (hD 11 1) (hD 11 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem lit21 (F : OField.OF K O) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11]) :
    O.le (K.mul (LibRing.castN K 529) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 21) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 23))) (K.mul (LibRing.castN K 528) (K.mul (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 22) (cgc K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 22))) := by
  have h1 := one_nn K O (O.le_total K.zero K.one)
  have t := lc21 K O h1 (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11]) rfl rfl (minors K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 hXg)
  rw [cgc21, cgc22, cgc23]
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (LibRing.castN K 529) (K.mul ((K.add (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 10) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11)) (K.mul (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 11) (co K [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] 10)))) (K.zero))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · show _ = K.add K.zero _; ring_z
  · show K.add (LibRing.sub K _ _) _ = _; ring_z

/-- **(A) for v-good lists of length 12 at index n = 21**: 529 c_21 c_23 ≤ 528 c_22² -/
theorem prod_lc21 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 12) :
    O.le (K.mul (LibRing.castN K 529) (K.mul (cgc K X X 21) (cgc K X X 23))) (K.mul (LibRing.castN K 528) (K.mul (cgc K X X 22) (cgc K X X 22))) := by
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
                          | nil => exact lit21 K O F y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 hXg
                          | cons y12 X => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hX))))))))))))

end LCL12

#print axioms LCL12.cert21
#print axioms LCL12.lc21
#print axioms LCL12.lit21
#print axioms LCL12.prod_lc21
