/-
  lib/GL2Inv.lean — T46 shared library, cycle 505 (G172): 2×2 invariant theorems.

  Any commutative ring, M 2×2:
    euler2      det(I − xM) = 1 − tr(M)x + det(M)x²
    tr_sq2      tr(M²) = tr(M)² − 2 det M
  (GL2Euler.det_IxA, Trace2.tr_pow (k = 2); stated with the names Matrix.trace and Det.det.)
  Lean 4 core only, no axioms.
-/
import lib.TensorNewton

namespace LibGL2Inv
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem tr2 : trace (toSemi K) 2 M = K.add (M 0 0) (M 1 1) := by
  show K.add (M 0 0) (K.add (M 1 1) K.zero) = _; lib_ring

/-- **det(I − xM) = 1 − tr(M)x + det(M)x².** -/
theorem euler2 (x : R) :
    det K 2 (imx K M x) = K.add (K.add K.one (K.neg (K.mul (trace (toSemi K) 2 M) x))) (K.mul (det K 2 M) (K.mul x x)) := by
  rw [LibGL2Euler.det_IxA, tr2, det_two]
  unfold LibEulerFactor2.F det2; lib_ring

/-- **tr(M²) = tr(M)² − 2 det M.** -/
theorem tr_sq2 :
    trace (toSemi K) 2 (mpow (toSemi K) 2 M 2)
      = K.add (K.mul (trace (toSemi K) 2 M) (trace (toSemi K) 2 M)) (K.neg (K.mul (K.add K.one K.one) (det K 2 M))) := by
  rw [LibTrace2.tr_pow, tr2, det_two]
  show K.add (K.mul (K.add (M 0 0) (M 1 1)) (K.add (M 0 0) (M 1 1)))
      (K.neg (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add K.one K.one))) = _
  unfold det2; lib_ring

end LibGL2Inv

#print axioms LibGL2Inv.euler2
#print axioms LibGL2Inv.tr_sq2

#print axioms LibGL2Inv.tr2
