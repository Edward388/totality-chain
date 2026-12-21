/-
  lib/DsumDet.lean — T46 shared library, cycle 463 (G129): determinant of a direct sum and its powers.

  Any commutative ring, A (n×n), B (m×m):
    det_dsum       det(A ⊕ B) = det A · det B                  (DetBlock.det_block)
    det_dsum_pow   det((A ⊕ B)^k) = (det A)^k (det B)^k        (CircDetPow.det_mpow)
  (Central character: determinant of a direct-sum representation = product of determinants.)
  Lean 4 core only, no axioms.
-/
import lib.Sym2Coef

namespace LibDsumDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibDsumPow

variable {R : Type} (K : CRing R)

/-- **det(A ⊕ B) = det A · det B.** -/
theorem det_dsum (A B : Nat → Nat → R) (n m : Nat) :
    det K (n + m) (dsum K A B n) = K.mul (det K n A) (det K m B) := by
  rw [LibDetBlock.det_block K m n _ (fun i j hi _ hj => by
    obtain ⟨t, ht⟩ := LibNatSub.le_ex hi
    rw [ht]; exact dsum_hilo K A B n t j hj)]
  rw [det_ext K n _ A (fun i j hi hj => dsum_lo K A B n i j hi hj),
    det_ext K m (fun i j => dsum K A B n (n + i) (n + j)) B (fun i j _ _ => dsum_hi K A B n i j)]

/-- **det((A ⊕ B)^k) = (det A)^k (det B)^k.** -/
theorem det_dsum_pow (A B : Nat → Nat → R) (n m k : Nat) :
    det K (n + m) (mpow (toSemi K) (n + m) (dsum K A B n) k) = K.mul (pw K (det K n A) k) (pw K (det K m B) k) := by
  rw [LibCircDetPow.det_mpow, det_dsum, LibCentralBinom2.pw_mul]

end LibDsumDet

#print axioms LibDsumDet.det_dsum
#print axioms LibDsumDet.det_dsum_pow
