/-
  lang/TangentNeg — LGL Shimura step, piece E10 (doubling commutes with negation: 2(−P) = −(2P)). For P = (x_1, y_1) with
  e (2 y_1) = 1, the point −P = (x_1, −y_1) has the inverse −e of 2(−y_1) (neg_inv), its tangent slope is −m
  (neg_tslope), the x-coordinate of the doubled point is unchanged (neg_x2) and the third point m x_3 + c of the tangent
  line changes sign (neg_y2), so 2(−P) = −(2P).
    neg_inv, neg_tslope, neg_x2, neg_y2
  Lean 4 core plus lang/TangentPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.TangentPoint

namespace TangentNeg

open DetChain LibRing ChordThird ChordPoint TangentThird TangentPoint

section
variable {R : Type} (K : CRing R)

theorem neg_inv (y1 e : R) (he : K.mul e (K.add y1 y1) = K.one) :
    K.mul (K.neg e) (K.add (K.neg y1) (K.neg y1)) = K.one := by
  rw [← he]
  lib_ring

theorem neg_tslope (a2 a4 x1 e : R) : tslope K a2 a4 x1 (K.neg e) = K.neg (tslope K a2 a4 x1 e) := by
  unfold tslope
  lib_ring

theorem neg_x2 (a2 a4 x1 e : R) :
    x3t K (pp K a2 (tslope K a2 a4 x1 (K.neg e))) x1 = x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1 := by
  rw [neg_tslope K a2 a4 x1 e]
  unfold x3t pp
  lib_ring

theorem neg_y2 (a2 a4 x1 y1 e : R) :
    K.add (K.mul (tslope K a2 a4 x1 (K.neg e)) (x3t K (pp K a2 (tslope K a2 a4 x1 (K.neg e))) x1))
        (cs K x1 (K.neg y1) (tslope K a2 a4 x1 (K.neg e)))
      = K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1))
        (cs K x1 y1 (tslope K a2 a4 x1 e))) := by
  rw [neg_tslope K a2 a4 x1 e]
  unfold x3t pp cs
  lib_ring

end

end TangentNeg

#print axioms TangentNeg.neg_inv
#print axioms TangentNeg.neg_tslope
#print axioms TangentNeg.neg_x2
#print axioms TangentNeg.neg_y2
