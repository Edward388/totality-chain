/-
  lang/ChordTan — LGL Shimura step, piece E10 (a chord that is tangent at its second point). For a monic cubic G with
  roots x_1, x_2 (x_1 − x_2 invertible) and third root x_3 = −p − x_1 − x_2, the derivative at x_2 is
      G'(x_2) = (x_2 − x_1)(x_2 − x_3)                                                              (deriv_roots)
  For the chord through P = (x_1, y_1), Q = (x_2, y_2) on the curve with third point of x-coordinate x_2 (so
  P + Q = ±Q), the chord slope m satisfies m · 2 y_2 = f'(x_2) (chord_tangent), hence m is the tangent slope at Q
  when 2 y_2 is invertible (tan_slope), and the tangent at Q meets the curve again at x_1 (tan_x): 2Q = −P.
    deriv_roots, chord_tangent, tan_slope, tan_x
  Lean 4 core plus lang/TangentPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.TangentPoint

namespace ChordTan

open DetChain LibRing ChordThird ChordPoint TangentThird TangentPoint

section
variable {R : Type} (K : CRing R)

/-- **G'(x_2) = (x_2 − x_1)(x_2 − x_3).** -/
theorem deriv_roots (p q r x1 x2 d : R) (h1 : gc K p q r x1 = K.zero) (h2 : gc K p q r x2 = K.zero)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    dg K p q x2 = K.mul (K.add x2 (K.neg x1)) (K.add x2 (K.neg (x3 K p x1 x2))) := by
  have e : K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul x2 x2)) (K.mul p (K.add x1 x2))) q
      = K.add (K.mul d (K.add (gc K p q r x1) (K.neg (gc K p q r x2))))
          (K.mul (K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul x2 x2)) (K.mul p (K.add x1 x2))) q)
            (K.add K.one (K.neg (K.mul d (K.add x1 (K.neg x2)))))) := by
    unfold gc
    lib_ring
  rw [h1, h2, hd] at e
  have hE : K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul x2 x2)) (K.mul p (K.add x1 x2))) q = K.zero := by
    rw [e]
    lib_ring
  have g : dg K p q x2 = K.add (K.mul (K.add x2 (K.neg x1)) (K.add x2 (K.neg (x3 K p x1 x2))))
      (K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul x2 x2)) (K.mul p (K.add x1 x2))) q) := by
    unfold dg x3
    lib_ring
  rw [g, hE]
  lib_ring

/-- **a chord whose third point lies over x_2 is tangent at Q: m · 2 y_2 = f'(x_2).** -/
theorem chord_tangent (a2 a4 a6 x1 y1 x2 y2 d : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1)
    (h2 : K.mul y2 y2 = fW K a2 a4 a6 x2) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one)
    (hx : x3 K (pp K a2 (slope K y1 y2 d)) x1 x2 = x2) :
    K.mul (slope K y1 y2 d) (K.add y2 y2) = dg K a2 a4 x2 := by
  have r1 := root_on K a2 a4 a6 (slope K y1 y2 d) (cs K x1 y1 (slope K y1 y2 d)) x1 y1 h1 (on_line1 K x1 y1 _)
  have r2 := root_on K a2 a4 a6 (slope K y1 y2 d) (cs K x1 y1 (slope K y1 y2 d)) x2 y2 h2 (on_line2 K x1 y1 x2 y2 d hd)
  have dr := deriv_roots K _ _ _ x1 x2 d r1 r2 hd
  rw [hx, dg_eq K a2 a4 (slope K y1 y2 d) (cs K x1 y1 (slope K y1 y2 d)) x2, on_line2 K x1 y1 x2 y2 d hd] at dr
  have e : dg K a2 a4 x2 = K.add (K.add (dg K a2 a4 x2) (K.neg (K.mul (K.mul (K.add K.one K.one) (slope K y1 y2 d)) y2)))
      (K.mul (slope K y1 y2 d) (K.add y2 y2)) := by lib_ring
  rw [e, dr]
  lib_ring

/-- **the chord slope is the tangent slope at Q.** -/
theorem tan_slope (a2 a4 a6 x1 y1 x2 y2 d e : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1)
    (h2 : K.mul y2 y2 = fW K a2 a4 a6 x2) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one)
    (hx : x3 K (pp K a2 (slope K y1 y2 d)) x1 x2 = x2) (he : K.mul e (K.add y2 y2) = K.one) :
    slope K y1 y2 d = tslope K a2 a4 x2 e := by
  have ct := chord_tangent K a2 a4 a6 x1 y1 x2 y2 d h1 h2 hd hx
  have k : K.mul (K.mul (slope K y1 y2 d) (K.add y2 y2)) e = K.mul (slope K y1 y2 d) (K.mul e (K.add y2 y2)) := by lib_ring
  unfold tslope
  rw [← ct, k, he]
  lib_ring

/-- **the tangent at Q meets the curve again over x_1.** -/
theorem tan_x (a2 x1 y1 x2 y2 d : R) (hx : x3 K (pp K a2 (slope K y1 y2 d)) x1 x2 = x2) :
    x3t K (pp K a2 (slope K y1 y2 d)) x2 = x1 := by
  have e : x3t K (pp K a2 (slope K y1 y2 d)) x2 = K.add (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (K.add x1 (K.neg x2)) := by
    unfold x3t x3
    lib_ring
  rw [e, hx]
  lib_ring

end

end ChordTan

#print axioms ChordTan.deriv_roots
#print axioms ChordTan.chord_tangent
#print axioms ChordTan.tan_slope
#print axioms ChordTan.tan_x
