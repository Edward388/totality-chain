/-
  lib/PsumDiag2.lean — T46 shared library, cycle 501 (G161): 2×2 diagonalizable version — s_k(tr A, det A) = α₀^k + α₁^k (all k).

  Any commutative ring, A 2×2, PQ = QP = I, PAQ = diag(α₀, α₁):
    s_diag      s_k(tr A, det A) = α₀^k + α₁^k
  (Trace2.tr_pow (tr A^k = s_k) and TracePowSim.tr_pow_diag (tr A^k = Σα_i^k) on the same trace;
   Psum2Roots required distinct roots and a field, here similarity alone suffices, any commutative ring.)
  Lean 4 core only, no axioms.
-/
import lib.Sym2PsumDiag

namespace LibPsumDiag2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet

variable {R : Type} (K : CRing R)

/-- **s_k(tr A, det A) = α₀^k + α₁^k.** -/
theorem s_diag (P Q A : Nat → Nat → R) (α : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hQP : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 Q P i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = dg K α i j) (k : Nat) :
    LibPsum2.s K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k
      = K.add (pw K (α 0) k) (pw K (α 1) k) := by
  rw [← LibTrace2.tr_pow, LibTracePowSim.tr_pow_diag K 2 P A Q α hPQ hQP hD k, sum_rng_succ, sum_rng_succ]
  show K.add (K.add K.zero (pw K (α 0) k)) (pw K (α 1) k) = _
  lib_ring

end LibPsumDiag2

#print axioms LibPsumDiag2.s_diag
