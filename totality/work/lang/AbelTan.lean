/-
  lang/AbelTan — LGL Shimura step, piece E5 (curve case: divisors of the tangent line and of a vertical line). For a
  cubic g with a double root x_1 (g(x_1) = 0, g'(x_1) = 0; lang/TangentThird)
      g(x) = (x − x_1)^2 (x − x_3),  x_3 = −p − 2 x_1                                        (gsplit2)
  so the tangent line ℓ at P = (x_1, y_1) has norm −(x − x_1)^2 (x − x_3): div(ℓ) = 2(P) + (R) − 3(O) (lnorm_tan).
  The vertical line v = x − x_1 vanishes exactly at P and −P: two points of the curve over x_1 have
  (y − y_1)(y + y_1) = 0 (vert_pts), so div(v) = (P) + (−P) − 2(O), i.e. (P) + (−P) ∼ 2(O).
    gsplit2, lnorm_tan, vert_pts
  Lean 4 core plus lang/AbelLine and lang/TangentThird; proofs by hand (lib_ring), no axioms.
-/
import lang.AbelLine
import lang.TangentThird

namespace AbelTan

open DetChain LibRing ChordThird ChordPoint TangentThird AbelLine

section
variable {R : Type} (K : CRing R)

/-- **a double root splits the cubic as (x − x_1)^2 (x − x_3).** -/
theorem gsplit2 (p q r x1 x : R) (h0 : gc K p q r x1 = K.zero) (h1 : dg K p q x1 = K.zero) :
    gc K p q r x = K.mul (K.mul (K.add x (K.neg x1)) (K.add x (K.neg x1))) (K.add x (K.neg (x3t K p x1))) := by
  have ha : alpha2 K p q x1 = K.zero := (alpha2_eq K p q x1).symm.trans h1
  have s0 := split2 K p q r x1 x1
  rw [h0, ha] at s0
  have hb : beta2 K p r x1 = K.zero := by
    calc beta2 K p r x1
        = K.add (K.add (K.mul (K.mul (K.add x1 (K.neg x1)) (K.add x1 (K.neg x1))) (K.add x1 (K.neg (x3t K p x1))))
            (K.mul K.zero x1)) (beta2 K p r x1) := by lib_ring
      _ = K.zero := s0.symm
  rw [split2 K p q r x1 x, ha, hb]
  lib_ring

/-- **div(tangent line) = 2(P) + (R) − 3(O).** -/
theorem lnorm_tan (a2 a4 a6 m c x y x1 : R) (hy : K.mul y y = fW K a2 a4 a6 x)
    (h0 : gc K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x1 = K.zero) (h1 : dg K (pp K a2 m) (qq K a4 m c) x1 = K.zero) :
    K.mul (ln K m c x y) (ln K m c x (K.neg y))
      = K.neg (K.mul (K.mul (K.add x (K.neg x1)) (K.add x (K.neg x1))) (K.add x (K.neg (x3t K (pp K a2 m) x1)))) := by
  rw [lnorm K a2 a4 a6 m c x y hy, gsplit2 K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x1 x h0 h1]

/-- **the points of the curve over x_1 are ±y_1.** -/
theorem vert_pts (a2 a4 a6 x1 y1 y : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (h : K.mul y y = fW K a2 a4 a6 x1) :
    K.mul (K.add y (K.neg y1)) (K.add y y1) = K.zero := by
  have e : K.mul (K.add y (K.neg y1)) (K.add y y1) = K.add (K.mul y y) (K.neg (K.mul y1 y1)) := by lib_ring
  rw [e, h, h1]
  lib_ring

end

end AbelTan

#print axioms AbelTan.gsplit2
#print axioms AbelTan.lnorm_tan
#print axioms AbelTan.vert_pts
