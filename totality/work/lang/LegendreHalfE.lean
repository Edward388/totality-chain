/-
  lang/LegendreHalfE — LGL Shimura step E10 (halving any 2-torsion point). On y^2 = x^3 + a_2 x^2 + a_4 x + a_6 with a
  root e of the cubic (a_6 = −(e^3 + a_2 e^2 + a_4 e), so (e, 0) has order 2), put A_4 = 3e^2 + 2 a_2 e + a_4 (the
  linear coefficient after moving e to 0). Then
      (3x^2 + 2a_2 x + a_4)^2 − (a_2 + 2x + e)(2y)^2 = ((x − e)^2 − A_4)^2                          (dbl_num_e)
  so x(2P) − e = ((x − e)^2 − A_4)^2 / (2y)^2, and
      (x − e)^2 = A_4   ⇒   x(2P) = e,  i.e. 2P = (e, 0)                                           (half_e)
  generalising lang/LegendreHalf (e = 0) to the other two points of order 2 ((1, 0), (λ, 0) on the Legendre curve).
    dbl_num_e, half_e
  Lean 4 core plus lang/ChordThird; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordThird

namespace LegendreHalfE

open DetChain LibRing ChordThird

section
variable {R : Type} (K : CRing R)

/-- **N^2 − (a_2 + 2x + e)(2y)^2 = ((x − e)^2 − A_4)^2.** -/
theorem dbl_num_e (a2 a4 e x y : R) (hy : K.mul y y = gc K a2 a4 (K.neg (K.add (K.add (K.mul e (K.mul e e)) (K.mul a2 (K.mul e e))) (K.mul a4 e))) x) :
    K.add (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4)) (K.neg (K.mul (K.add (K.add a2 (K.add x x)) e) (K.mul (K.add y y) (K.add y y))))
    = K.mul (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) := by
  have e1 : K.mul (K.add y y) (K.add y y) = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul y y) := by lib_ring
  rw [e1, hy]
  unfold gc
  lib_ring

/-- **(x − e)^2 = A_4 and (2y) d = 1 give x(2P) = e.** -/
theorem half_e (a2 a4 e x y d : R) (hy : K.mul y y = gc K a2 a4 (K.neg (K.add (K.add (K.mul e (K.mul e e)) (K.mul a2 (K.mul e e))) (K.mul a4 e))) x) (hd : K.mul (K.add y y) d = K.one)
    (hx : K.mul (K.add x (K.neg e)) (K.add x (K.neg e)) = (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4)) :
    K.add (K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d)) (K.neg a2)) (K.neg (K.add x x))) (K.neg e) = K.zero := by
  have e2 : K.add (K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d)) (K.neg a2)) (K.neg (K.add x x))) (K.neg e)
      = K.add (K.mul (K.mul d d) (K.add (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4)) (K.neg (K.mul (K.add (K.add a2 (K.add x x)) e) (K.mul (K.add y y) (K.add y y))))))
        (K.mul (K.add (K.add a2 (K.add x x)) e) (K.add (K.mul (K.mul (K.add y y) d) (K.mul (K.add y y) d)) (K.neg K.one))) := by
    lib_ring
  have h0 : (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) = K.zero := by
    rw [hx]
    lib_ring
  rw [e2, dbl_num_e K a2 a4 e x y hy, hd, h0]
  lib_ring

end

end LegendreHalfE

#print axioms LegendreHalfE.dbl_num_e
#print axioms LegendreHalfE.half_e
