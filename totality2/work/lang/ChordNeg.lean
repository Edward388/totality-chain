/-
  lang/ChordNeg — LGL Shimura step, piece E10 (negation is a homomorphism of the chord law). For P_1 = (x_1, y_1),
  P_2 = (x_2, y_2) and their negatives −P_i = (x_i, −y_i) (same d), the chord sum satisfies
      x((−P_1) + (−P_2)) = x(P_1 + P_2),   y((−P_1) + (−P_2)) = −y(P_1 + P_2)                    (neg_x, neg_y)
  i.e. −(P_1 + P_2) = (−P_1) + (−P_2), and −P lies on y^2 = f(x) when P does (neg_on).
    neg_slope, neg_x, neg_y, neg_on
  Lean 4 core plus lang/ChordRat; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordRat

namespace ChordNeg

open DetChain LibRing ChordThird ChordPoint ChordRat

section
variable {R : Type} (K : CRing R)

theorem neg_slope (y1 y2 d : R) : slope K (K.neg y1) (K.neg y2) d = K.neg (slope K y1 y2 d) := by
  unfold slope
  lib_ring

theorem neg_x (a2 x1 y1 x2 y2 d : R) :
    x3 K (pp K a2 (slope K (K.neg y1) (K.neg y2) d)) x1 x2 = x3 K (pp K a2 (slope K y1 y2 d)) x1 x2 := by
  unfold x3 pp slope
  lib_ring

theorem neg_y (a2 x1 y1 x2 y2 d : R) :
    ySum K a2 x1 (K.neg y1) x2 (K.neg y2) d = K.neg (ySum K a2 x1 y1 x2 y2 d) := by
  unfold ySum cs x3 pp slope
  lib_ring

theorem neg_on (a2 a4 a6 x y : R) (h : K.mul y y = fW K a2 a4 a6 x) : K.mul (K.neg y) (K.neg y) = fW K a2 a4 a6 x := by
  rw [← h]
  lib_ring

end

end ChordNeg

#print axioms ChordNeg.neg_slope
#print axioms ChordNeg.neg_x
#print axioms ChordNeg.neg_y
#print axioms ChordNeg.neg_on
