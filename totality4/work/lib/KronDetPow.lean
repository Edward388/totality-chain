/-
  lib/KronDetPow.lean — T46 shared library, cycle 484 (G146): determinant of powers of Kronecker products.

  Any commutative ring, A (n×n), B (m×m), n = n'+1, m = m'+1:
    det_kron_pow   det((A⊗B)^k) = ((det A)^m (det B)^n)^k = (det A)^{mk} (det B)^{nk}
  (CircDetPow.det_mpow + KronDetGen.det_kron; Rankin–Selberg central character ω_π^m ω_σ^n.)
  Lean 4 core only, no axioms.
-/
import lib.KronPowFlat

namespace LibKronDetPow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibKronDetGen

variable {R : Type} (K : CRing R)

/-- **det((A⊗B)^k) = ((det A)^m (det B)^n)^k.** -/
theorem det_kron_pow (A B : Nat → Nat → R) (n' m' k : Nat) :
    det K ((m' + 1) * (n' + 1)) (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) k)
      = K.mul (pw K (det K (n' + 1) A) ((m' + 1) * k)) (pw K (det K (m' + 1) B) ((n' + 1) * k)) := by
  rw [LibCircDetPow.det_mpow, det_kron, LibCentralBinom2.pw_mul, ← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r]

end LibKronDetPow

#print axioms LibKronDetPow.det_kron_pow
