/-
  lang/LegendreHalfEC — LGL Shimura step E10 (the converse of lang/LegendreHalfE). Over a field datum, with 2y
  invertible and e a root of the cubic, x(2P) = e forces (x − e)^2 = A_4 = 3e^2 + 2a_2 e + a_4:
      x(2P) − e = d^2 ((x − e)^2 − A_4)^2   ⇒   ((x − e)^2 − A_4)^2 = 0   ⇒   (x − e)^2 = A_4      (half_e_conv)
  so the halves of every point of order 2 are exactly the points with (x − e)^2 = A_4.
    half_e_conv
  Lean 4 core plus lang/LegendreHalfE and lang/AbelL2; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreHalfE
import lang.AbelL2

namespace LegendreHalfEC

open DetChain LibRing ChordThird ChordPoint ChordGroup AbelL2 LegendreHalfE

section
variable {R : Type} (K : CRing R)

/-- **x(2P) = e with 2y invertible gives (x − e)^2 = A_4.** -/
theorem half_e_conv (F : FD K) (a2 a4 e x y d : R) (hy : K.mul y y = gc K a2 a4 (K.neg (K.add (K.add (K.mul e (K.mul e e)) (K.mul a2 (K.mul e e))) (K.mul a4 e))) x) (hd : K.mul (K.add y y) d = K.one)
    (h0 : K.add (K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d)) (K.neg a2)) (K.neg (K.add x x))) (K.neg e) = K.zero) :
    K.mul (K.add x (K.neg e)) (K.add x (K.neg e)) = (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4) := by
  have e2 : K.add (K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) d)) (K.neg a2)) (K.neg (K.add x x))) (K.neg e)
      = K.add (K.mul (K.mul d d) (K.add (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4)) (K.neg (K.mul (K.add (K.add a2 (K.add x x)) e) (K.mul (K.add y y) (K.add y y))))))
        (K.mul (K.add (K.add a2 (K.add x x)) e) (K.add (K.mul (K.mul (K.add y y) d) (K.mul (K.add y y) d)) (K.neg K.one))) := by
    lib_ring
  rw [e2, dbl_num_e K a2 a4 e x y hy, hd] at h0
  have h1 : K.mul (K.mul d d) (K.mul (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4)))) = K.zero := by
    rw [← h0]
    lib_ring
  have h2 : K.mul (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) = K.zero := by
    have e3 : K.mul (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) = K.add (K.mul (K.mul (K.add y y) (K.add y y)) (K.mul (K.mul d d) (K.mul (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))))))
        (K.mul (K.mul (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4)))) (K.add K.one (K.neg (K.mul (K.mul (K.add y y) d) (K.mul (K.add y y) d))))) := by
      lib_ring
    rw [e3, h1, hd]
    lib_ring
  have h3 : (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) = K.zero := sq_zero K F _ h2
  have e4 : K.mul (K.add x (K.neg e)) (K.add x (K.neg e)) = K.add (K.add (K.mul (K.add x (K.neg e)) (K.add x (K.neg e))) (K.neg (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4))) (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul e e)) (K.mul (K.add a2 a2) e)) a4) := by lib_ring
  rw [e4, h3]
  lib_ring

end

end LegendreHalfEC

#print axioms LegendreHalfEC.half_e_conv
