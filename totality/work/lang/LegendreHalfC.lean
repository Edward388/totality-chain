/-
  lang/LegendreHalfC — LGL Shimura step E10 (the converse of lang/LegendreHalf). On y^2 = x^3 + a_2 x^2 + a_4 x over a
  field datum, with 2y invertible, x(2P) = 0 forces x^2 = a_4:
      x(2P) = d^2 (x^2 − a_4)^2   (d = (2y)^(−1))   ⇒   (x^2 − a_4)^2 = 0   ⇒   x^2 = a_4             (half_conv)
  so the halves of (0, 0) are exactly the points with x^2 = a_4 (x = ±√λ on the Legendre curve).
    half_conv
  Lean 4 core plus lang/LegendreHalf and lang/AbelL2; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreHalf
import lang.AbelL2

namespace LegendreHalfC

open DetChain LibRing ChordThird ChordPoint ChordGroup AbelL2 LegendreHalf

section
variable {R : Type} (K : CRing R)

/-- **x(2P) = 0 with 2y invertible gives x^2 = a_4.** -/
theorem half_conv (F : FD K) (a2 a4 x y d : R) (hy : K.mul y y = gc K a2 a4 K.zero x) (hd : K.mul (K.add y y) d = K.one)
    (h0 : K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d)) (K.neg a2)) (K.neg (K.add x x)) = K.zero) :
    K.mul x x = a4 := by
  have e : K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d)) (K.neg a2)) (K.neg (K.add x x))
      = K.add (K.mul (K.mul d d) (K.add (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4)) (K.neg (K.mul (K.add a2 (K.add x x)) (K.mul (K.add y y) (K.add y y))))))
        (K.mul (K.add a2 (K.add x x)) (K.add (K.mul (K.mul (K.add y y) d) (K.mul (K.add y y) d)) (K.neg K.one))) := by
    lib_ring
  rw [e, dbl_num K a2 a4 x y hy, hd] at h0
  have h1 : K.mul (K.mul d d) (K.mul (K.add (K.mul x x) (K.neg a4)) (K.add (K.mul x x) (K.neg a4))) = K.zero := by
    rw [← h0]
    lib_ring
  have h2 : K.mul (K.add (K.mul x x) (K.neg a4)) (K.add (K.mul x x) (K.neg a4)) = K.zero := by
    have e2 : K.mul (K.add (K.mul x x) (K.neg a4)) (K.add (K.mul x x) (K.neg a4)) = K.add (K.mul (K.mul (K.add y y) (K.add y y)) (K.mul (K.mul d d) (K.mul (K.add (K.mul x x) (K.neg a4)) (K.add (K.mul x x) (K.neg a4)))))
        (K.mul (K.mul (K.add (K.mul x x) (K.neg a4)) (K.add (K.mul x x) (K.neg a4))) (K.add K.one (K.neg (K.mul (K.mul (K.add y y) d) (K.mul (K.add y y) d))))) := by
      lib_ring
    rw [e2, h1, hd]
    lib_ring
  have h3 : (K.add (K.mul x x) (K.neg a4)) = K.zero := sq_zero K F _ h2
  have e3 : K.mul x x = K.add (K.add (K.mul x x) (K.neg a4)) a4 := by lib_ring
  rw [e3, h3]
  lib_ring

end

end LegendreHalfC

#print axioms LegendreHalfC.half_conv
