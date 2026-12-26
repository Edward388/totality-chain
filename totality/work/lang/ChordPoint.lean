/-
  lang/ChordPoint — LGL Shimura step, piece E10 (the chord sum of two points of y^2 = f(x),
  f(x) = x^3 + a_2 x^2 + a_4 x + a_6). For points (x_1, y_1), (x_2, y_2) on the curve with d (x_1 − x_2) = 1 put
  m = (y_1 − y_2) d, c = y_1 − m x_1 (slope, cs). Then both points lie on the line y = m x + c (on_line1, on_line2),
  g(x) = f(x) − (m x + c)^2 is the cubic of lang/ChordThird with p = a_2 − m^2, q = a_4 − 2 m c, r = a_6 − c^2
  (g_eq), and the third point
      x_3 = −p − x_1 − x_2 = m^2 − a_2 − x_1 − x_2,  y_3 = m x_3 + c   satisfies   y_3^2 = f(x_3)      (chord_point)
  so −(P_1 + P_2) = (x_3, y_3) is again on the curve: the group law is given by polynomials in the coordinates and d.
    fW, slope, cs, pp, qq, rr, on_line1, on_line2, g_eq, root_on, chord_point
  Lean 4 core plus lang/ChordThird; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordThird

namespace ChordPoint

open DetChain LibRing ChordThird

section
variable {R : Type} (K : CRing R)

/-- f(x) = x^3 + a_2 x^2 + a_4 x + a_6. -/
def fW (a2 a4 a6 x : R) : R := gc K a2 a4 a6 x

def slope (y1 y2 d : R) : R := K.mul (K.add y1 (K.neg y2)) d
def cs (x1 y1 m : R) : R := K.add y1 (K.neg (K.mul m x1))

def pp (a2 m : R) : R := K.add a2 (K.neg (K.mul m m))
def qq (a4 m c : R) : R := K.add a4 (K.neg (K.mul (K.add K.one K.one) (K.mul m c)))
def rr (a6 c : R) : R := K.add a6 (K.neg (K.mul c c))

theorem on_line1 (x1 y1 m : R) : K.add (K.mul m x1) (cs K x1 y1 m) = y1 := by
  unfold cs
  lib_ring

theorem on_line2 (x1 y1 x2 y2 d : R) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.add (K.mul (slope K y1 y2 d) x2) (cs K x1 y1 (slope K y1 y2 d)) = y2 := by
  have e : K.add (K.mul (slope K y1 y2 d) x2) (cs K x1 y1 (slope K y1 y2 d))
      = K.add y1 (K.neg (K.mul (K.add y1 (K.neg y2)) (K.mul d (K.add x1 (K.neg x2))))) := by
    unfold cs slope
    lib_ring
  rw [e, hd]
  lib_ring

theorem g_eq (a2 a4 a6 m c x : R) :
    gc K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x
      = K.add (fW K a2 a4 a6 x) (K.neg (K.mul (K.add (K.mul m x) c) (K.add (K.mul m x) c))) := by
  unfold fW gc pp qq rr
  lib_ring

/-- a point of the curve on the line is a root of g. -/
theorem root_on (a2 a4 a6 m c x y : R) (hy : K.mul y y = fW K a2 a4 a6 x) (hl : K.add (K.mul m x) c = y) :
    gc K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x = K.zero := by
  rw [g_eq K a2 a4 a6 m c x, hl, ← hy]
  lib_ring

/-- **the third point of the chord lies on the curve.** -/
theorem chord_point (a2 a4 a6 x1 y1 x2 y2 d : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1)
    (h2 : K.mul y2 y2 = fW K a2 a4 a6 x2) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.mul (K.add (K.mul (slope K y1 y2 d) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2)) (cs K x1 y1 (slope K y1 y2 d)))
        (K.add (K.mul (slope K y1 y2 d) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2)) (cs K x1 y1 (slope K y1 y2 d)))
      = fW K a2 a4 a6 (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) := by
  have r1 := root_on K a2 a4 a6 (slope K y1 y2 d) (cs K x1 y1 (slope K y1 y2 d)) x1 y1 h1 (on_line1 K x1 y1 _)
  have r2 := root_on K a2 a4 a6 (slope K y1 y2 d) (cs K x1 y1 (slope K y1 y2 d)) x2 y2 h2 (on_line2 K x1 y1 x2 y2 d hd)
  have t := third_root K _ _ _ x1 x2 d r1 r2 hd
  rw [g_eq] at t
  have e : ∀ a b : R, K.add a (K.neg b) = K.zero → b = a := fun a b h => by
    have e2 : b = K.add (K.add b (K.neg a)) a := by lib_ring
    rw [e2]
    have e3 : K.add b (K.neg a) = K.neg (K.add a (K.neg b)) := by lib_ring
    rw [e3, h]
    lib_ring
  exact e _ _ t

end

end ChordPoint

#print axioms ChordPoint.fW
#print axioms ChordPoint.slope
#print axioms ChordPoint.cs
#print axioms ChordPoint.pp
#print axioms ChordPoint.qq
#print axioms ChordPoint.rr
#print axioms ChordPoint.on_line1
#print axioms ChordPoint.on_line2
#print axioms ChordPoint.g_eq
#print axioms ChordPoint.root_on
#print axioms ChordPoint.chord_point
