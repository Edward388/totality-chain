/-
  lib/TensorPsumDiag.lean — T46 shared library, cycle 498 (G160): tensor power sums of diagonalizable Satake matrices.

  Any commutative ring, PAQ = diag α (n×n, PQ = QP = I), P'BQ' = diag β (m×m, P'Q' = Q'P' = I):
    tensor_psum_diag   tr (fl(A⊗B))^k = Σ_{i<n} Σ_{j<m} (α_i β_j)^k
  (KronPowFlat.tr_fl_pow + TracePowSim.tr_pow_diag twice + product of sums = double sum.)
  Lean 4 core only, no axioms.
-/
import lib.TracePowSim

namespace LibTensorPsumDiag
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibKron LibKronDetGen

variable {R : Type} (K : CRing R)

/-- **tr (A⊗B)^k = Σ_{i,j} (α_iβ_j)^k.** -/
theorem tensor_psum_diag (n' m' : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < n' + 1 → j < n' + 1 → mmul (toSemi K) (n' + 1) P Q i j = idM K i j)
    (hQP : ∀ i j, i < n' + 1 → j < n' + 1 → mmul (toSemi K) (n' + 1) Q P i j = idM K i j)
    (hD : ∀ i j, i < n' + 1 → j < n' + 1 → mmul (toSemi K) (n' + 1) (mmul (toSemi K) (n' + 1) P A) Q i j = dg K α i j)
    (hPQ' : ∀ i j, i < m' + 1 → j < m' + 1 → mmul (toSemi K) (m' + 1) P' Q' i j = idM K i j)
    (hQP' : ∀ i j, i < m' + 1 → j < m' + 1 → mmul (toSemi K) (m' + 1) Q' P' i j = idM K i j)
    (hD' : ∀ i j, i < m' + 1 → j < m' + 1 → mmul (toSemi K) (m' + 1) (mmul (toSemi K) (m' + 1) P' B) Q' i j = dg K β i j)
    (k : Nat) :
    trace (toSemi K) ((m' + 1) * (n' + 1)) (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) k)
      = sum (toSemi K) (fun i => sum (toSemi K) (fun j => pw K (K.mul (α i) (β j)) k) (rng (m' + 1))) (rng (n' + 1)) := by
  rw [LibKronPowFlat.tr_fl_pow, LibTracePowSim.tr_pow_diag K (n' + 1) P A Q α hPQ hQP hD k,
    LibTracePowSim.tr_pow_diag K (m' + 1) P' B Q' β hPQ' hQP' hD' k]
  refine Eq.trans (sum_mul_sum (toSemi K) _ _ _ _) ?_
  exact sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => (LibCentralBinom2.pw_mul K (α i) (β j) k).symm) _) _

end LibTensorPsumDiag

#print axioms LibTensorPsumDiag.tensor_psum_diag
