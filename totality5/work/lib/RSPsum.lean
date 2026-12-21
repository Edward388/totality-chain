/-
  lib/RSPsum.lean — T46 shared library, cycle 444 (G108): Rankin–Selberg local power sums.

  Field, C = comp c n (distinct roots α_0…α_n), C' = comp c' m (distinct roots β_0…β_m):
    rs_psum    tr((C⊗C')^k) = Σ_{i≤n} Σ_{j≤m} (α_i β_j)^k
  (Kron.ptr_kron_pow + RootPsum.tr_roots twice + product of sums = double sum, (αβ)^k = α^k β^k.
   General n, m version of the GL2×GL2→GL4 Satake data (αγ, αδ, βγ, βδ) of agent1 lang/TensorLocal.)
  Lean 4 core only, no axioms.
-/
import lib.Sym2

namespace LibRSPsum
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibKron

variable {R : Type} (K : CRing R)

/-- **tr((C⊗C')^k) = Σ_{i,j} (α_iβ_j)^k.** -/
theorem rs_psum (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (c c' : Nat → R) (n m : Nat) (α β : Nat → R)
    (hα : ∀ i, i < n + 1 → K.add (pw K (α i) (n + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K (α i) l)) (rng (n + 1))) = K.zero)
    (hβ : ∀ j, j < m + 1 → K.add (pw K (β j) (m + 1)) (sum (toSemi K) (fun l => K.mul (c' l) (pw K (β j) l)) (rng (m + 1))) = K.zero)
    (dα : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → α i ≠ α j)
    (dβ : ∀ i j, i < m + 1 → j < m + 1 → i ≠ j → β i ≠ β j) (k : Nat) :
    ptr K (n + 1) (m + 1) (ppow K (n + 1) (m + 1) (kron K (comp K c n) (comp K c' m)) k)
      = sum (toSemi K) (fun i => sum (toSemi K) (fun j => pw K (K.mul (α i) (β j)) k) (rng (m + 1))) (rng (n + 1)) := by
  rw [ptr_kron_pow, LibRootPsum.tr_roots K c n α hα hK h10 hinv dα k, LibRootPsum.tr_roots K c' m β hβ hK h10 hinv dβ k]
  refine Eq.trans (sum_mul_sum (toSemi K) _ _ _ _) ?_
  exact sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => (LibCentralBinom2.pw_mul K (α i) (β j) k).symm) _) _

end LibRSPsum

#print axioms LibRSPsum.rs_psum
