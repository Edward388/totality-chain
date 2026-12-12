/-
  lib/QuadDsum.lean — T46 shared library, cycle 615 (G345): x² coefficient of a direct-sum local factor.

  Any commutative ring, A n×n, B m×m:
    quad_dsum   ∃ Q, det(I − x(A⊕B)) = 1 − x(trA + trB) + x²(e₂A + trA·trB + e₂B) + x³Q
  Lean 4 core only, no axioms.
-/
import lib.NewtonGen2

namespace LibQuadDsum
open DetChain LibRing LibSum LibSemi LibMat LibDet LibEulerSum LibCharQuad

variable {R : Type} (K : CRing R) (x : R)

theorem quad_dsum (n m : Nat) (A B : Nat → Nat → R) :
    ∃ Q, det K (n + m) (imx K (dsum K A B n) x)
      = K.add (K.add (K.add K.one (K.neg (K.mul x (K.add (trace (toSemi K) n A) (trace (toSemi K) m B)))))
          (K.mul (K.mul x x) (K.add (K.add (e2 K n A) (K.mul (trace (toSemi K) n A) (trace (toSemi K) m B))) (e2 K m B))))
          (K.mul (K.mul (K.mul x x) x) Q) := by
  obtain ⟨Q1, h1⟩ := quad_coeff K x n A
  obtain ⟨Q2, h2⟩ := quad_coeff K x m B
  rw [det_dsum_euler, h1, h2]
  generalize trace (toSemi K) n A = a; generalize trace (toSemi K) m B = b
  generalize e2 K n A = e; generalize e2 K m B = f
  exact ⟨K.add (K.add (K.add (K.add Q1 Q2) (K.neg (K.add (K.mul a f) (K.mul b e))))
      (K.mul x (K.add (K.mul e f) (K.neg (K.add (K.mul a Q2) (K.mul b Q1))))))
      (K.add (K.mul (K.mul x x) (K.add (K.mul e Q2) (K.mul f Q1))) (K.mul (K.mul (K.mul x x) x) (K.mul Q1 Q2))), by lib_ring⟩

end LibQuadDsum

#print axioms LibQuadDsum.quad_dsum
