/-
  lib/CharThree.lean — T46 shared library, cycle 615 (G372, G373): coefficients of the 3×3 local factor and Newton k = 3.

  Any commutative ring, M 3×3, c_k = CharPolyC.c:
    c1_3, c2_3, c3_3   c₁ = tr M, c₂ = sum of principal 2×2 minors, c₃ = det M (expanded form)
    newton3_3          tr M³ = c₁³ − 3c₁c₂ + 3c₃
  Lean 4 core only, no axioms.
-/
import lib.OrbitPrime

namespace LibCharThree
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCharPolyC

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem c1_3 : c K 1 3 M = (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) := by
  rw [c1]; show K.add (M 0 0) (K.add (M 1 1) (K.add (M 2 2) K.zero)) = _; lib_ring

theorem c2_3 : c K 2 3 M = (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) := by
  rw [c2, LibE2Small.e2_three]

theorem c3_3 : c K 3 3 M = (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2))))) := by
  rw [cn, LibDet3.det_three]; unfold LibDet3.sarrus; lib_ring

/-- **tr M³ = c₁³ − 3c₁c₂ + 3c₃.** -/
theorem newton3_3 : trace (toSemi K) 3 (mpow (toSemi K) 3 M 3)
    = K.add (K.add (K.mul (K.mul (c K 1 3 M) (c K 1 3 M)) (c K 1 3 M)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (c K 1 3 M) (c K 2 3 M))))) (K.mul (K.add (K.add K.one K.one) K.one) (c K 3 3 M)) := by
  rw [c1_3, c2_3, c3_3]
  show (K.add (K.add (K.mul (K.add (K.mul (K.add (K.mul K.one (M 0 0)) (K.add (K.mul K.zero (M 1 0)) (K.add (K.mul K.zero (M 2 0)) K.zero))) (M 0 0)) (K.add (K.mul (K.add (K.mul K.one (M 0 1)) (K.add (K.mul K.zero (M 1 1)) (K.add (K.mul K.zero (M 2 1)) K.zero))) (M 1 0)) (K.add (K.mul (K.add (K.mul K.one (M 0 2)) (K.add (K.mul K.zero (M 1 2)) (K.add (K.mul K.zero (M 2 2)) K.zero))) (M 2 0)) K.zero))) (M 0 0)) (K.add (K.mul (K.add (K.mul (K.add (K.mul K.one (M 0 0)) (K.add (K.mul K.zero (M 1 0)) (K.add (K.mul K.zero (M 2 0)) K.zero))) (M 0 1)) (K.add (K.mul (K.add (K.mul K.one (M 0 1)) (K.add (K.mul K.zero (M 1 1)) (K.add (K.mul K.zero (M 2 1)) K.zero))) (M 1 1)) (K.add (K.mul (K.add (K.mul K.one (M 0 2)) (K.add (K.mul K.zero (M 1 2)) (K.add (K.mul K.zero (M 2 2)) K.zero))) (M 2 1)) K.zero))) (M 1 0)) (K.add (K.mul (K.add (K.mul (K.add (K.mul K.one (M 0 0)) (K.add (K.mul K.zero (M 1 0)) (K.add (K.mul K.zero (M 2 0)) K.zero))) (M 0 2)) (K.add (K.mul (K.add (K.mul K.one (M 0 1)) (K.add (K.mul K.zero (M 1 1)) (K.add (K.mul K.zero (M 2 1)) K.zero))) (M 1 2)) (K.add (K.mul (K.add (K.mul K.one (M 0 2)) (K.add (K.mul K.zero (M 1 2)) (K.add (K.mul K.zero (M 2 2)) K.zero))) (M 2 2)) K.zero))) (M 2 0)) K.zero))) (K.add (K.add (K.mul (K.add (K.mul (K.add (K.mul K.zero (M 0 0)) (K.add (K.mul K.one (M 1 0)) (K.add (K.mul K.zero (M 2 0)) K.zero))) (M 0 0)) (K.add (K.mul (K.add (K.mul K.zero (M 0 1)) (K.add (K.mul K.one (M 1 1)) (K.add (K.mul K.zero (M 2 1)) K.zero))) (M 1 0)) (K.add (K.mul (K.add (K.mul K.zero (M 0 2)) (K.add (K.mul K.one (M 1 2)) (K.add (K.mul K.zero (M 2 2)) K.zero))) (M 2 0)) K.zero))) (M 0 1)) (K.add (K.mul (K.add (K.mul (K.add (K.mul K.zero (M 0 0)) (K.add (K.mul K.one (M 1 0)) (K.add (K.mul K.zero (M 2 0)) K.zero))) (M 0 1)) (K.add (K.mul (K.add (K.mul K.zero (M 0 1)) (K.add (K.mul K.one (M 1 1)) (K.add (K.mul K.zero (M 2 1)) K.zero))) (M 1 1)) (K.add (K.mul (K.add (K.mul K.zero (M 0 2)) (K.add (K.mul K.one (M 1 2)) (K.add (K.mul K.zero (M 2 2)) K.zero))) (M 2 1)) K.zero))) (M 1 1)) (K.add (K.mul (K.add (K.mul (K.add (K.mul K.zero (M 0 0)) (K.add (K.mul K.one (M 1 0)) (K.add (K.mul K.zero (M 2 0)) K.zero))) (M 0 2)) (K.add (K.mul (K.add (K.mul K.zero (M 0 1)) (K.add (K.mul K.one (M 1 1)) (K.add (K.mul K.zero (M 2 1)) K.zero))) (M 1 2)) (K.add (K.mul (K.add (K.mul K.zero (M 0 2)) (K.add (K.mul K.one (M 1 2)) (K.add (K.mul K.zero (M 2 2)) K.zero))) (M 2 2)) K.zero))) (M 2 1)) K.zero))) (K.add (K.add (K.mul (K.add (K.mul (K.add (K.mul K.zero (M 0 0)) (K.add (K.mul K.zero (M 1 0)) (K.add (K.mul K.one (M 2 0)) K.zero))) (M 0 0)) (K.add (K.mul (K.add (K.mul K.zero (M 0 1)) (K.add (K.mul K.zero (M 1 1)) (K.add (K.mul K.one (M 2 1)) K.zero))) (M 1 0)) (K.add (K.mul (K.add (K.mul K.zero (M 0 2)) (K.add (K.mul K.zero (M 1 2)) (K.add (K.mul K.one (M 2 2)) K.zero))) (M 2 0)) K.zero))) (M 0 2)) (K.add (K.mul (K.add (K.mul (K.add (K.mul K.zero (M 0 0)) (K.add (K.mul K.zero (M 1 0)) (K.add (K.mul K.one (M 2 0)) K.zero))) (M 0 1)) (K.add (K.mul (K.add (K.mul K.zero (M 0 1)) (K.add (K.mul K.zero (M 1 1)) (K.add (K.mul K.one (M 2 1)) K.zero))) (M 1 1)) (K.add (K.mul (K.add (K.mul K.zero (M 0 2)) (K.add (K.mul K.zero (M 1 2)) (K.add (K.mul K.one (M 2 2)) K.zero))) (M 2 1)) K.zero))) (M 1 2)) (K.add (K.mul (K.add (K.mul (K.add (K.mul K.zero (M 0 0)) (K.add (K.mul K.zero (M 1 0)) (K.add (K.mul K.one (M 2 0)) K.zero))) (M 0 2)) (K.add (K.mul (K.add (K.mul K.zero (M 0 1)) (K.add (K.mul K.zero (M 1 1)) (K.add (K.mul K.one (M 2 1)) K.zero))) (M 1 2)) (K.add (K.mul (K.add (K.mul K.zero (M 0 2)) (K.add (K.mul K.zero (M 1 2)) (K.add (K.mul K.one (M 2 2)) K.zero))) (M 2 2)) K.zero))) (M 2 2)) K.zero))) K.zero))) = _
  lib_ring

end LibCharThree

#print axioms LibCharThree.c3_3
#print axioms LibCharThree.newton3_3

#print axioms LibCharThree.c1_3
#print axioms LibCharThree.c2_3
