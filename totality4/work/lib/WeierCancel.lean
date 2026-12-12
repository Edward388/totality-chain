/-
  lib/WeierCancel.lean — T46 shared library, cycle 791 (G726): (P + Q) + (−Q) = P (chord addition, general position).

  P = (x₀, y₀), Q = (x₁, y₁), y₁ = y₀ + l(x₁ − x₀), x₂ = l² + a₁l − a₂ − x₀ − x₁, y₂ = y₀ + l(x₂ − x₀),
  R = P + Q = (x₂, −y₂ − a₁x₂ − a₃), −Q = (x₁, −y₁ − a₁x₁ − a₃), l' = −l − a₁.
    slope_back    y_R − y_(−Q) = l'(x₂ − x₁)            (slope l' of the line through R and −Q)
    cancel_x      l'² + a₁l' − a₂ − x₂ − x₁ = x₀
    cancel_y      −(y_R + l'(x₀ − x₂)) − a₁x₀ − a₃ = y₀  — hence R + (−Q) = P
  Lean 4 core only, no axioms.
-/
import lib.WeierChangeCount

namespace LibWeierCancel
open DetChain LibRing

variable {R : Type} (K : CRing R) (a1 a2 a3 l x0 y0 x1 : R)

theorem slope_back : (K.add (K.add (K.add (K.neg (K.add y0 (K.mul l (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0))))) (K.neg (K.mul a1 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1))))) (K.neg a3)) (K.neg (K.add (K.add (K.neg (K.add y0 (K.mul l (K.add x1 (K.neg x0))))) (K.neg (K.mul a1 x1))) (K.neg a3)))) = (K.mul (K.add (K.neg l) (K.neg a1)) (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x1))) := by lib_ring

theorem cancel_x : (K.add (K.add (K.add (K.add (K.mul (K.add (K.neg l) (K.neg a1)) (K.add (K.neg l) (K.neg a1))) (K.mul a1 (K.add (K.neg l) (K.neg a1)))) (K.neg a2)) (K.neg (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)))) (K.neg x1)) = x0 := by lib_ring

/-- **(P + Q) + (−Q) = P.** -/
theorem cancel_y : (K.add (K.add (K.neg (K.add (K.add (K.add (K.neg (K.add y0 (K.mul l (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0))))) (K.neg (K.mul a1 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1))))) (K.neg a3)) (K.mul (K.add (K.neg l) (K.neg a1)) (K.add x0 (K.neg (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1))))))) (K.neg (K.mul a1 x0))) (K.neg a3)) = y0 := by lib_ring

end LibWeierCancel

#print axioms LibWeierCancel.slope_back
#print axioms LibWeierCancel.cancel_x
#print axioms LibWeierCancel.cancel_y
