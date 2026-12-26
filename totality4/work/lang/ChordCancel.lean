/-
  lang/ChordCancel — LGL Shimura step, piece E10 (the chord law cancels: (P_1 + P_2) + (−P_2) = P_1). For P_1, P_2 on the
  line of slope m (d (x_1 − x_2) = 1) with sum S = (x_S, y_S) (lang/ChordRat) and e (x_S − x_2) = 1, the chord through
  S and −P_2 = (x_2, −y_2) has slope −m, and its sum is P_1:
      slope(S, −P_2) = −m,   x(S + (−P_2)) = x_1,   y(S + (−P_2)) = y_1          (cancel_slope, cancel_x, cancel_y)
  No curve equation is used: the reflected line of P_1 P_2 passes through S and −P_2, with third point −P_1.
    cancel_slope_gen, cancel_x_gen, cancel_slope, cancel_x, cancel_y
  Lean 4 core plus lang/ChordRat; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordRat

namespace ChordCancel

open DetChain LibRing ChordThird ChordPoint ChordRat

section
variable {R : Type} (K : CRing R)

theorem cancel_slope_gen (m c xS x2 y2 e : R) (h2 : K.add (K.mul m x2) c = y2)
    (he : K.mul e (K.add xS (K.neg x2)) = K.one) :
    K.mul (K.add (K.neg (K.add (K.mul m xS) c)) (K.neg (K.neg y2))) e = K.neg m := by
  have key : K.mul (K.add (K.neg (K.add (K.mul m xS) c)) (K.neg (K.neg y2))) e
      = K.add (K.mul (K.neg m) (K.mul e (K.add xS (K.neg x2)))) (K.mul e (K.add y2 (K.neg (K.add (K.mul m x2) c)))) := by
    lib_ring
  rw [key, he, h2]
  lib_ring

theorem cancel_x_gen (a2 m x1 x2 : R) : x3 K (pp K a2 (K.neg m)) (x3 K (pp K a2 m) x1 x2) x2 = x1 := by
  unfold x3 pp
  lib_ring

/-- **the chord through S and −P_2 has slope −m.** -/
theorem cancel_slope (a2 x1 y1 x2 y2 d e : R) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one)
    (he : K.mul e (K.add (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (K.neg x2)) = K.one) :
    slope K (ySum K a2 x1 y1 x2 y2 d) (K.neg y2) e = K.neg (slope K y1 y2 d) :=
  cancel_slope_gen K (slope K y1 y2 d) (cs K x1 y1 (slope K y1 y2 d)) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) x2 y2 e
    (on_line2 K x1 y1 x2 y2 d hd) he

/-- **x(S + (−P_2)) = x_1.** -/
theorem cancel_x (a2 x1 y1 x2 y2 d e : R) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one)
    (he : K.mul e (K.add (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (K.neg x2)) = K.one) :
    x3 K (pp K a2 (slope K (ySum K a2 x1 y1 x2 y2 d) (K.neg y2) e)) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) x2 = x1 := by
  rw [cancel_slope K a2 x1 y1 x2 y2 d e hd he]
  exact cancel_x_gen K a2 (slope K y1 y2 d) x1 x2

/-- **y(S + (−P_2)) = y_1.** -/
theorem cancel_y (a2 x1 y1 x2 y2 d e : R) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one)
    (he : K.mul e (K.add (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (K.neg x2)) = K.one) :
    ySum K a2 (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (ySum K a2 x1 y1 x2 y2 d) x2 (K.neg y2) e = y1 := by
  show K.neg (K.add (K.mul (slope K (ySum K a2 x1 y1 x2 y2 d) (K.neg y2) e)
      (x3 K (pp K a2 (slope K (ySum K a2 x1 y1 x2 y2 d) (K.neg y2) e)) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) x2))
      (cs K (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (ySum K a2 x1 y1 x2 y2 d) (slope K (ySum K a2 x1 y1 x2 y2 d) (K.neg y2) e))) = y1
  rw [cancel_x K a2 x1 y1 x2 y2 d e hd he, cancel_slope K a2 x1 y1 x2 y2 d e hd he]
  unfold ySum cs
  lib_ring

end

end ChordCancel

#print axioms ChordCancel.cancel_slope_gen
#print axioms ChordCancel.cancel_x_gen
#print axioms ChordCancel.cancel_slope
#print axioms ChordCancel.cancel_x
#print axioms ChordCancel.cancel_y
