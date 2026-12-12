/-
  lib/HeckeDiag.lean — T46 shared library, cycle 503 (G165, G166): Satake form of Hecke sequences and power sums of direct sums.

  Any commutative ring:
    u_hS           (uw (α+β) (αβ) k).1 = h_k(α, β)          (two-step induction, TridiagConst.hS_rec)
    u_diag         2×2, PQ = QP = I, PAQ = diag(α₀, α₁) ⇒ u_k(tr A, det A) = h_k(α₀, α₁)      (G165)
    dsum_psum_diag diagonalizable A, B ⇒ tr (A ⊕ B)^k = Σ α_i^k + Σ β_j^k                       (G166)
  (Satake form of Hecke eigenvalues a_{p^k} = complete homogeneous symmetric function; power sums of a direct-sum representation = sum.)
  Lean 4 core only, no axioms.
-/
import lib.DiagLocalGen

namespace LibHeckeDiag
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibPow2 LibTridiagConst LibEulerSum

variable {R : Type} (K : CRing R)

theorem u_hS (α β : R) : ∀ k, (uw K (K.add α β) (K.mul α β) k).1 = hS K α β k
    ∧ (uw K (K.add α β) (K.mul α β) (k + 1)).1 = hS K α β (k + 1)
  | 0 => ⟨rfl, by
      show K.add (K.mul (K.add α β) K.one) (K.neg (K.mul (K.mul α β) K.zero)) = K.add (K.mul K.one α) (K.mul β K.one)
      lib_ring⟩
  | k + 1 => by
    have ⟨h0, h1⟩ := u_hS α β k
    refine ⟨h1, ?_⟩
    show K.add (K.mul (K.add α β) (uw K (K.add α β) (K.mul α β) (k + 1)).1) (K.neg (K.mul (K.mul α β) (uw K (K.add α β) (K.mul α β) k).1))
      = hS K α β (k + 2)
    rw [h0, h1, hS_rec]

theorem u_diag (P Q A : Nat → Nat → R) (α : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hQP : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 Q P i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = dg K α i j) (k : Nat) :
    (uw K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k).1 = hS K (α 0) (α 1) k := by
  have ht : K.add (A 0 0) (A 1 1) = K.add (α 0) (α 1) := by
    have := LibPsumDiag2.s_diag K P Q A α hPQ hQP hD 1
    rw [show pw K (α 0) 1 = α 0 by show K.mul K.one (α 0) = α 0; lib_ring,
      show pw K (α 1) 1 = α 1 by show K.mul K.one (α 1) = α 1; lib_ring] at this
    exact this
  have hd : K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = K.mul (α 0) (α 1) := by
    have := LibSym2PsumDiag.detA_diag K P Q A α hPQ hD
    rw [LibDet.det_two] at this; exact this
  rw [ht, hd]; exact (u_hS K (α 0) (α 1) k).1

/-- **tr (A ⊕ B)^k = Σ α_i^k + Σ β_j^k.** -/
theorem dsum_psum_diag (n m : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j)
    (hD : ∀ i j, i < n → j < n → mmul (toSemi K) n (mmul (toSemi K) n P A) Q i j = dg K α i j)
    (hPQ' : ∀ i j, i < m → j < m → mmul (toSemi K) m P' Q' i j = idM K i j)
    (hQP' : ∀ i j, i < m → j < m → mmul (toSemi K) m Q' P' i j = idM K i j)
    (hD' : ∀ i j, i < m → j < m → mmul (toSemi K) m (mmul (toSemi K) m P' B) Q' i j = dg K β i j) (k : Nat) :
    trace (toSemi K) (n + m) (mpow (toSemi K) (n + m) (dsum K A B n) k)
      = K.add (sum (toSemi K) (fun i => pw K (α i) k) (rng n)) (sum (toSemi K) (fun j => pw K (β j) k) (rng m)) := by
  rw [LibDsumPow.tr_dsum_pow, LibTracePowSim.tr_pow_diag K n P A Q α hPQ hQP hD k,
    LibTracePowSim.tr_pow_diag K m P' B Q' β hPQ' hQP' hD' k]

end LibHeckeDiag

#print axioms LibHeckeDiag.u_hS
#print axioms LibHeckeDiag.u_diag
#print axioms LibHeckeDiag.dsum_psum_diag
