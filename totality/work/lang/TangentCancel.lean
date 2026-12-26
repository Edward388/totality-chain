/-
  lang/TangentCancel — LGL Shimura step, piece E10 (the chord law cancels after doubling: 2P + (−P) = P). For
  P = (x_1, y_1), a slope m (the tangent slope tslope of lang/TangentPoint), D = 2P with x_D = m^2 − a_2 − 2 x_1 and
  y_D = −(m x_D + c), c = y_1 − m x_1, and e (x_D − x_1) = 1, the chord through D and −P = (x_1, −y_1) has slope −m
  and its sum is P:
      slope(D, −P) = −m,   x(D + (−P)) = x_1,   y(D + (−P)) = y_1                      (tc_slope, tc_x, tc_y)
  No curve equation is used (lang/ChordCancel.cancel_slope_gen with P_2 = P).
    yD, tc_slope, tc_x, tc_y
  Lean 4 core plus lang/ChordCancel and lang/TangentPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordCancel
import lang.TangentPoint

namespace TangentCancel

open DetChain LibRing ChordThird ChordPoint ChordRat ChordCancel TangentThird TangentPoint

section
variable {R : Type} (K : CRing R)

/-- y of the doubled point. -/
def yD (a2 x1 y1 m : R) : R := K.neg (K.add (K.mul m (x3t K (pp K a2 m) x1)) (cs K x1 y1 m))

/-- **the chord through 2P and −P has slope −m.** -/
theorem tc_slope (a2 x1 y1 m e : R) (he : K.mul e (K.add (x3t K (pp K a2 m) x1) (K.neg x1)) = K.one) :
    slope K (yD K a2 x1 y1 m) (K.neg y1) e = K.neg m :=
  cancel_slope_gen K m (cs K x1 y1 m) (x3t K (pp K a2 m) x1) x1 y1 e (on_line1 K x1 y1 m) he

/-- **x(2P + (−P)) = x_1.** -/
theorem tc_x (a2 x1 y1 m e : R) (he : K.mul e (K.add (x3t K (pp K a2 m) x1) (K.neg x1)) = K.one) :
    x3 K (pp K a2 (slope K (yD K a2 x1 y1 m) (K.neg y1) e)) (x3t K (pp K a2 m) x1) x1 = x1 := by
  rw [tc_slope K a2 x1 y1 m e he]
  unfold x3 x3t pp
  lib_ring

/-- **y(2P + (−P)) = y_1.** -/
theorem tc_y (a2 x1 y1 m e : R) (he : K.mul e (K.add (x3t K (pp K a2 m) x1) (K.neg x1)) = K.one) :
    ySum K a2 (x3t K (pp K a2 m) x1) (yD K a2 x1 y1 m) x1 (K.neg y1) e = y1 := by
  show K.neg (K.add (K.mul (slope K (yD K a2 x1 y1 m) (K.neg y1) e)
      (x3 K (pp K a2 (slope K (yD K a2 x1 y1 m) (K.neg y1) e)) (x3t K (pp K a2 m) x1) x1))
      (cs K (x3t K (pp K a2 m) x1) (yD K a2 x1 y1 m) (slope K (yD K a2 x1 y1 m) (K.neg y1) e))) = y1
  rw [tc_x K a2 x1 y1 m e he, tc_slope K a2 x1 y1 m e he]
  unfold yD cs
  lib_ring

end

end TangentCancel

#print axioms TangentCancel.yD
#print axioms TangentCancel.tc_slope
#print axioms TangentCancel.tc_x
#print axioms TangentCancel.tc_y
