/-
  lang/TangentKummer — LGL Shimura step, piece E10 (the x-coordinate of 2P depends only on x(P): the duplication
  formula). For P = (x_1, y_1) on y^2 = f(x) = x^3 + a_2 x^2 + a_4 x + a_6 with e (2 y_1) = 1, the doubled point of
  lang/TangentPoint has
      x(2P) = e^2 Φ(x_1),   Φ(x) = x^4 − 2 a_4 x^2 − 8 a_6 x + a_4^2 − 4 a_2 a_6                     (kum_dbl)
  (so x(2P) · 4 f(x_1) = Φ(x_1)), and Φ = f'^2 − 4 (a_2 + 2x) f (phi_eq).
    phi, phi_eq, dbl_key, kum_dbl
  Lean 4 core plus lang/TangentPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.TangentPoint

namespace TangentKummer

open DetChain LibRing ChordThird ChordPoint TangentThird TangentPoint

section
variable {R : Type} (K : CRing R)

/-- Φ(x) = x^4 − 2 a_4 x^2 − 8 a_6 x + a_4^2 − 4 a_2 a_6. -/
def phi (a2 a4 a6 x : R) : R :=
  K.add (K.add (K.add (K.add (K.mul (K.mul x x) (K.mul x x)) (K.neg (K.mul (K.add K.one K.one) (K.mul a4 (K.mul x x)))))
    (K.neg (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul a6 x)))) (K.mul a4 a4))
    (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul a2 a6)))

theorem phi_eq (a2 a4 a6 x : R) :
    phi K a2 a4 a6 x
      = K.add (K.mul (dg K a2 a4 x) (dg K a2 a4 x)) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add a2 (K.add x x)) (fW K a2 a4 a6 x)))) := by
  unfold phi dg fW gc
  lib_ring

theorem dbl_key (a2 a4 x1 y1 e : R) :
    x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1
      = K.add (K.mul (K.mul e e) (K.add (K.mul (dg K a2 a4 x1) (dg K a2 a4 x1))
            (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add a2 (K.add x1 x1)) (K.mul y1 y1))))))
          (K.mul (K.add (K.mul e (K.add y1 y1)) (K.neg K.one)) (K.mul (K.add (K.mul e (K.add y1 y1)) K.one) (K.add a2 (K.add x1 x1)))) := by
  unfold x3t pp tslope
  lib_ring

/-- **x(2P) = e^2 Φ(x(P)).** -/
theorem kum_dbl (a2 a4 a6 x1 y1 e : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (he : K.mul e (K.add y1 y1) = K.one) :
    x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1 = K.mul (K.mul e e) (phi K a2 a4 a6 x1) := by
  rw [dbl_key K a2 a4 x1 y1 e, he, h1, phi_eq K a2 a4 a6 x1]
  lib_ring

end

end TangentKummer

#print axioms TangentKummer.phi
#print axioms TangentKummer.phi_eq
#print axioms TangentKummer.dbl_key
#print axioms TangentKummer.kum_dbl
