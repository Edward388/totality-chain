/-
  lang/LegendreHalfYE — LGL Shimura step E10 (the y-coordinate of the halves of any point of order 2). On
  y^2 = x^3 + a_2 x^2 + a_4 x + a_6 with a root e of the cubic (a_6 = −(e^3 + a_2 e^2 + a_4 e)) and
  A_4 = 3e^2 + 2a_2 e + a_4, the cubic splits as
      x^3 + a_2 x^2 + a_4 x + a_6 = (x − e)^2 (a_2 + 2x + e) + (x − e)(A_4 − (x − e)^2)                  (cubic_split)
  so at a half of (e, 0) ((x − e)^2 = A_4, lang/LegendreHalfE)
      y^2 = (x − e)^2 (a_2 + 2x + e)                                                              (half_y_e)
  generalising lang/LegendreHalfY (e = 0).
    cubic_split, half_y_e
  Lean 4 core plus lang/ChordThird; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordThird

namespace LegendreHalfYE

open DetChain LibRing ChordThird

section
variable {R : Type} (K : CRing R)

/-- **the cubic as (x − e)^2 (a_2 + 2x + e) + (x − e)(A_4 − (x − e)^2).** -/
theorem cubic_split (a2 a4 e x : R) :
    gc K a2 a4 (K.neg (K.add (K.add (K.mul e (K.mul e e)) (K.mul a2 (K.mul e e))) (K.mul a4 e))) x = K.add (K.mul (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.add (K.add a2 (K.add x x)) e))
      (K.mul (K.add x (K.neg e)) (K.add (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4) (K.neg (K.mul (K.add x (K.neg e)) (K.add x (K.neg e)))))) := by
  unfold gc
  lib_ring

/-- **at a half of (e, 0), y^2 = (x − e)^2 (a_2 + 2x + e).** -/
theorem half_y_e (a2 a4 e x y : R) (hy : K.mul y y = gc K a2 a4 (K.neg (K.add (K.add (K.mul e (K.mul e e)) (K.mul a2 (K.mul e e))) (K.mul a4 e))) x) (hx : K.mul (K.add x (K.neg e)) (K.add x (K.neg e)) = (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4)) :
    K.mul y y = K.mul (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.add (K.add a2 (K.add x x)) e) := by
  rw [hy, cubic_split K a2 a4 e x, hx]
  lib_ring

end

end LegendreHalfYE

#print axioms LegendreHalfYE.cubic_split
#print axioms LegendreHalfYE.half_y_e
