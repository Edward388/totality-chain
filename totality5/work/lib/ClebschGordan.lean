/-
  lib/ClebschGordan.lean — T46 shared library, cycle 477 (G138, power-sum version): A ⊗ Sym²A = Sym³A ⊕ (det A)·A.

  Any commutative ring, A 2×2 (t, d), k ≥ 1:
    cg_psum    tr((A ⊗ Sym²A)^k) = tr((Sym³A)^k) + d^k tr(A^k)
  (Kron.ptr_kron_pow (n = 2, m = 3) + Sym2.tr_s2_pow + Sym3Mul.tr_s3_pow:
   s_k(s_k² − d^k) = (s_k³ − 2s_k d^k) + d^k s_k — local power-sum version of the Clebsch–Gordan decomposition.
   The 6×6 determinant version det(I − x(A⊗Sym²A)) = det(I − x Sym³A)·det(I − xdA) awaits 6×6 determinant tools.)
  Lean 4 core only, no axioms.
-/
import lib.Sym3Satake

namespace LibClebschGordan
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron

variable {R : Type} (K : CRing R)

/-- **tr((A⊗Sym²A)^{k+1}) = tr((Sym³A)^{k+1}) + d^{k+1} tr(A^{k+1}).** -/
theorem cg_psum (A : Nat → Nat → R) (k : Nat) :
    ptr K 2 3 (ppow K 2 3 (kron K A (LibSym2.s2 K A)) (k + 1))
      = K.add (trace (toSemi K) 4 (mpow (toSemi K) 4 (LibSym3.s3 K A) (k + 1)))
          (K.mul (pw K (det K 2 A) (k + 1)) (trace (toSemi K) 2 (mpow (toSemi K) 2 A (k + 1)))) := by
  rw [ptr_kron_pow, LibSym2.tr_s2_pow, LibSym3Mul.tr_s3_pow]
  have ht : trace (toSemi K) 2 (mpow (toSemi K) 2 A (k + 1))
      = K.add (mpow (toSemi K) 2 A (k + 1) 0 0) (mpow (toSemi K) 2 A (k + 1) 1 1) := by
    show K.add (mpow (toSemi K) 2 A (k + 1) 0 0) (K.add (mpow (toSemi K) 2 A (k + 1) 1 1) K.zero) = _; lib_ring
  rw [ht]
  generalize K.add (mpow (toSemi K) 2 A (k + 1) 0 0) (mpow (toSemi K) 2 A (k + 1) 1 1) = T
  generalize pw K (det K 2 A) (k + 1) = D
  lib_ring

end LibClebschGordan

#print axioms LibClebschGordan.cg_psum
