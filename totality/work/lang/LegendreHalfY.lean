/-
  lang/LegendreHalfY — LGL Shimura step E10 (the y-coordinate of the halves of (0, 0)). On y^2 = x^3 + a_2 x^2 + a_4 x,
  a point with x^2 = a_4 (a half of (0, 0), lang/LegendreHalf, lang/LegendreHalfC) has
      y^2 = x^2 (a_2 + 2x)                                                                        (half_y)
  and on the Legendre curve (a_2 = −(1 + λ), a_4 = λ = x^2)
      y^2 = −(x (1 − x))^2                                                                        (leg_half_y)
  so the four halves (±√λ, ·) are defined over F(√λ, √−1): the field of the level 4 structure.
    half_y, leg_half_y
  Lean 4 core plus lang/ChordThird; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordThird

namespace LegendreHalfY

open DetChain LibRing ChordThird

section
variable {R : Type} (K : CRing R)

/-- **y^2 = x^2 (a_2 + 2x) when x^2 = a_4.** -/
theorem half_y (a2 a4 x y : R) (hy : K.mul y y = gc K a2 a4 K.zero x) (hx : K.mul x x = a4) :
    K.mul y y = K.mul (K.mul x x) (K.add a2 (K.add x x)) := by
  rw [hy, ← hx]
  unfold gc
  lib_ring

/-- **on the Legendre curve y^2 = −(x (1 − x))^2.** -/
theorem leg_half_y (a2 a4 x y : R) (hy : K.mul y y = gc K a2 a4 K.zero x) (hx : K.mul x x = a4)
    (hl : a2 = K.neg (K.add K.one a4)) :
    K.mul y y = K.neg (K.mul (K.mul x (K.add K.one (K.neg x))) (K.mul x (K.add K.one (K.neg x)))) := by
  rw [half_y K a2 a4 x y hy hx, hl, ← hx]
  lib_ring

end

end LegendreHalfY

#print axioms LegendreHalfY.half_y
#print axioms LegendreHalfY.leg_half_y
