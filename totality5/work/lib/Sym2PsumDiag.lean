/-
  lib/Sym2PsumDiag.lean — T46 shared library, cycle 499 (G162): symmetric square power sums of a diagonalizable A.

  Any commutative ring, A 2×2, PQ = QP = I, PAQ = diag(α₀, α₁) (within range):
    detA_diag      det A = α₀ α₁
    sym2_psum      tr (Sym²A)^{k+1} = α₀^{2(k+1)} + (α₀α₁)^{k+1} + α₁^{2(k+1)}
  (Sym2.tr_s2_pow with TracePowSim.tr_pow_diag and CGGen.detD.)
  Lean 4 core only, no axioms.
-/
import lib.TensorPsumDiag

namespace LibSym2PsumDiag
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet

variable {R : Type} (K : CRing R) (P Q A : Nat → Nat → R) (α : Nat → R)
  (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
  (hQP : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 Q P i j = idM K i j)
  (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = dg K α i j)

include hPQ hD in
theorem detA_diag : det K 2 A = K.mul (α 0) (α 1) := by
  rw [← LibCGGen.detD K P Q A hPQ, det_ext K 2 _ (dg K α) hD, LibCircDet.det_diag]
  show K.mul (α 0) (K.mul (α 1) K.one) = _; lib_ring

include hPQ hQP hD in
/-- **tr (Sym²A)^{k+1} = α₀^{2(k+1)} + (α₀α₁)^{k+1} + α₁^{2(k+1)}.** -/
theorem sym2_psum (k : Nat) :
    trace (toSemi K) 3 (mpow (toSemi K) 3 (LibSym2.s2 K A) (k + 1))
      = K.add (K.add (pw K (K.mul (α 0) (α 0)) (k + 1)) (pw K (K.mul (α 0) (α 1)) (k + 1))) (pw K (K.mul (α 1) (α 1)) (k + 1)) := by
  rw [LibSym2.tr_s2_pow, LibTracePowSim.tr_pow_diag K 2 P A Q α hPQ hQP hD (k + 1), detA_diag K P Q A α hPQ hD,
    LibCentralBinom2.pw_mul, LibCentralBinom2.pw_mul, LibCentralBinom2.pw_mul]
  rw [sum_rng_succ, sum_rng_succ]
  show K.add (K.mul (K.add (K.add K.zero (pw K (α 0) (k + 1))) (pw K (α 1) (k + 1)))
      (K.add (K.add K.zero (pw K (α 0) (k + 1))) (pw K (α 1) (k + 1)))) _ = _
  generalize pw K (α 0) (k + 1) = a
  generalize pw K (α 1) (k + 1) = b
  lib_ring

end LibSym2PsumDiag

#print axioms LibSym2PsumDiag.detA_diag
#print axioms LibSym2PsumDiag.sym2_psum
