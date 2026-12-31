/-
  lang/LegendreHalf — LGL Shimura step E10 (halving the 2-torsion point (0, 0)). On y^2 = x^3 + a_2 x^2 + a_4 x
  (a_6 = 0, so (0, 0) has order 2; the Legendre curve has a_2 = −(1 + λ), a_4 = λ) the tangent slope at P = (x, y) is
  m = (3 x^2 + 2 a_2 x + a_4)/(2 y) and x(2P) = m^2 − a_2 − 2x. The numerator identity
      (3 x^2 + 2 a_2 x + a_4)^2 − (a_2 + 2x)(2y)^2 = (x^2 − a_4)^2                                  (dbl_num)
  gives x(2P) = (x^2 − a_4)^2 / (2y)^2, so
      x^2 = a_4   ⇒   x(2P) = 0,   i.e. 2P = (0, 0)                                                (half_zero)
  the points P with 2P = (0, 0) are those with x^2 = a_4 (x = ±√λ on the Legendre curve): the level 4 structure above
  the level 2 structure of lang/LegendreTors2.
    dbl_num, half_zero
  Lean 4 core plus lang/ChordThird; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordThird

namespace LegendreHalf

open DetChain LibRing ChordThird

section
variable {R : Type} (K : CRing R)

/-- **(3x^2 + 2a_2 x + a_4)^2 − (a_2 + 2x)(2y)^2 = (x^2 − a_4)^2 on y^2 = x^3 + a_2 x^2 + a_4 x.** -/
theorem dbl_num (a2 a4 x y : R) (hy : K.mul y y = gc K a2 a4 K.zero x) :
    K.add (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4)) (K.neg (K.mul (K.add a2 (K.add x x)) (K.mul (K.add y y) (K.add y y))))
    = K.mul (K.add (K.mul x x) (K.neg a4)) (K.add (K.mul x x) (K.neg a4)) := by
  have e : K.mul (K.add y y) (K.add y y) = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul y y) := by lib_ring
  rw [e, hy]
  unfold gc
  lib_ring

/-- **x^2 = a_4 and (2y) d = 1 give x(2P) = m^2 − a_2 − 2x = 0.** -/
theorem half_zero (a2 a4 x y d : R) (hy : K.mul y y = gc K a2 a4 K.zero x) (hd : K.mul (K.add y y) d = K.one)
    (hx : K.mul x x = a4) :
    K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d)) (K.neg a2)) (K.neg (K.add x x)) = K.zero := by
  have e : K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d)) (K.neg a2)) (K.neg (K.add x x))
      = K.add (K.mul (K.mul d d) (K.add (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4)) (K.neg (K.mul (K.add a2 (K.add x x)) (K.mul (K.add y y) (K.add y y))))))
        (K.mul (K.add a2 (K.add x x)) (K.add (K.mul (K.mul (K.add y y) d) (K.mul (K.add y y) d)) (K.neg K.one))) := by
    lib_ring
  rw [e, dbl_num K a2 a4 x y hy, hd, hx]
  lib_ring

end

end LegendreHalf

#print axioms LegendreHalf.dbl_num
#print axioms LegendreHalf.half_zero
