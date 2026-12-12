/-
  lib/NormMulQ.lean — T46 shared library: the quadratic norm N(z) = z · z^p (any commutative ring):
    nq_mul    N(z w) = N(z) N(w)
    nq_pow    N(z) = z^(p+1)
    nq_unit   N(z) t = 1 ⇒ z (z^p t) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadConjZ

namespace LibNormMulQ
open DetChain LibRing

variable {R : Type} (K : CRing R) (k : Nat)

/-- The quadratic norm z · z^p. -/
def nq (z : R) : R := K.mul z (pw K z (k + 1))

theorem nq_mul (z w : R) : nq K k (K.mul z w) = K.mul (nq K k z) (nq K k w) := by
  show K.mul (K.mul z w) (pw K (K.mul z w) (k + 1)) = K.mul (K.mul z (pw K z (k + 1))) (K.mul w (pw K w (k + 1)))
  rw [LibEuler.mul_pw_r]; generalize pw K z (k + 1) = u; generalize pw K w (k + 1) = v; lib_ring

theorem nq_pow (z : R) : nq K k z = pw K z (k + 2) := by
  show K.mul z (pw K z (k + 1)) = K.mul (pw K z (k + 1)) z
  generalize pw K z (k + 1) = u; lib_ring

theorem nq_unit (z t : R) (h : K.mul (nq K k z) t = K.one) : K.mul z (K.mul (pw K z (k + 1)) t) = K.one := by
  rw [← h]; show _ = K.mul (K.mul z (pw K z (k + 1))) t; generalize pw K z (k + 1) = u; lib_ring

end LibNormMulQ

#print axioms LibNormMulQ.nq_mul
#print axioms LibNormMulQ.nq_pow
#print axioms LibNormMulQ.nq_unit
