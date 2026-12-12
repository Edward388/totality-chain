/-
  lib/TensorSatake.lean — T46 shared library, cycle 449 (G116): uniqueness of the tensor Satake polynomial.

  Any commutative ring, A, B 2×2, 1, 2, 3, 4 cancellable (k x = k y ⇒ x = y):
    tensor_unique   if 4×4 companion matrices C(c), C(c') both satisfy tr C^k = tr((A⊗B)^k) (1 ≤ k ≤ 4), then c = c'
  (So the Satake polynomial of GL2 × GL2 → GL4 is determined by the traces s_k(A)s_k(B) of A⊗B (Satake2);
   PsumDetermine.coeff_unique and PowTrace.ptr_trace.)
  Lean 4 core only, no axioms.
-/
import lib.KronFactor

namespace LibTensorSatake
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCompanion LibKron

variable {R : Type} (K : CRing R)

/-- **Four traces of A⊗B determine the coefficients of the 4×4 companion matrix.** -/
theorem tensor_unique (A B : Nat → Nat → R) (c c' : Nat → R)
    (hc : ∀ k, 1 ≤ k → k ≤ 4 → trace (toSemi K) 4 (mpow (toSemi K) 4 (comp K c 3) k) = ptr K 2 2 (ppow K 2 2 (kron K A B) k))
    (hc' : ∀ k, 1 ≤ k → k ≤ 4 → trace (toSemi K) 4 (mpow (toSemi K) 4 (comp K c' 3) k) = ptr K 2 2 (ppow K 2 2 (kron K A B) k))
    (hinv : ∀ k, 1 ≤ k → k ≤ 4 → ∀ x y, K.mul (castN K k) x = K.mul (castN K k) y → x = y)
    (d : Nat) (hd : d ≤ 3) : c d = c' d :=
  LibPsumDetermine.coeff_unique K c c' 3 (fun k h1 h4 => by
    rw [LibPowTrace.ptr_trace, LibPowTrace.ptr_trace]
    exact (hc k h1 h4).trans (hc' k h1 h4).symm) hinv d hd

end LibTensorSatake

#print axioms LibTensorSatake.tensor_unique
