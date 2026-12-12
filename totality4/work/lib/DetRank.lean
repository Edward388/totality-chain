/-
  lib/DetRank.lean — T46 shared library, cycle 364 (G38): the determinant of a narrow product is 0.

  Field K (decidable equality, inv):
    det_narrow    A (m×n), B (n×m), n < m ⇒ det_m (Σ_{j<n} A_ij B_jk) = 0
  (The first n + 1 rows of A are dependent in Kⁿ (VecDep); those coefficients also kill the rows of AB, contradicting DetKernel2.det_ne_iff.)
  Lean 4 core only, no axioms.
-/
import lib.JacobiConj

namespace LibDetRank
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} [DecidableEq R] (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero)
  (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hK h10 hinv in
/-- **n < m ⇒ det(AB) = 0.** -/
theorem det_narrow (n r : Nat) (A B : Nat → Nat → R) :
    det K (n + 1 + r) (fun i k => sum (toSemi K) (fun j => K.mul (A i j) (B j k)) (rng n)) = K.zero := by
  obtain ⟨x, ⟨k0, hk0, hxk⟩, hx⟩ := LibVecDep.dep_of_more K hK h10 inv hinv n A
  let x' : Nat → R := fun i => cond (Nat.blt i (n + 1)) (x i) K.zero
  have hx'A : ∀ j, j < n → sum (toSemi K) (fun i => K.mul (x' i) (A i j)) (rng (n + 1 + r)) = K.zero := by
    intro j hj
    rw [rng_add, sum_append (toSemi K), sum_map]
    have e1 : sum (toSemi K) (fun i => K.mul (x' i) (A i j)) (rng (n + 1)) = sum (toSemi K) (fun i => K.mul (x i) (A i j)) (rng (n + 1)) :=
      sum_ext_mem (toSemi K) _ _ _ (fun i hi => by
        show K.mul (cond (Nat.blt i (n + 1)) (x i) K.zero) _ = _; rw [LibDetAlt.blt_true (LibBinom.mem_rng hi)]; rfl)
    have e2 : sum (toSemi K) (fun a => K.mul (x' (n + 1 + a)) (A (n + 1 + a) j)) (rng r) = K.zero := by
      rw [sum_ext (toSemi K) _ (fun _ => K.mul K.zero K.zero) (fun a => by
        show K.mul (cond (Nat.blt (n + 1 + a) (n + 1)) _ K.zero) _ = _
        rw [LibDetAlt.blt_false (Nat.le_add_right _ _)]; show K.mul K.zero _ = _; lib_ring)]
      exact (sum_mul (toSemi K) K.zero (fun _ => K.zero) (rng r)).symm.trans (by show K.mul _ K.zero = K.zero; lib_ring)
    rw [e1, e2, hx j hj]; show K.add K.zero K.zero = K.zero; lib_ring
  by_cases hd : det K (n + 1 + r) (fun i k => sum (toSemi K) (fun j => K.mul (A i j) (B j k)) (rng n)) = K.zero
  · exact hd
  · exfalso
    have hI := (LibDetKernel2.det_ne_iff K hK h10 inv hinv (n + 1 + r) _).mp hd x' (fun k _ => by
      -- Σ_i x'_i Σ_j A_ij B_jk = Σ_j (Σ_i x'_i A_ij) B_jk
      have e : sum (toSemi K) (fun i => K.mul (x' i) (sum (toSemi K) (fun j => K.mul (A i j) (B j k)) (rng n))) (rng (n + 1 + r))
          = sum (toSemi K) (fun j => K.mul (sum (toSemi K) (fun i => K.mul (x' i) (A i j)) (rng (n + 1 + r))) (B j k)) (rng n) := by
        rw [sum_ext (toSemi K) _ (fun i => sum (toSemi K) (fun j => K.mul (K.mul (x' i) (A i j)) (B j k)) (rng n)) (fun i => by
          refine Eq.trans (mul_sum (toSemi K) _ _ _) ?_
          apply sum_ext (toSemi K); intro j; show K.mul (x' i) (K.mul (A i j) (B j k)) = _; lib_ring)]
        rw [sum_swap (toSemi K)]
        apply sum_ext (toSemi K); intro j
        exact (sum_mul (toSemi K) _ _ _).symm
      show sum (toSemi K) (fun i => K.mul (x' i) (sum (toSemi K) (fun j => K.mul (A i j) (B j k)) (rng n))) (rng (n + 1 + r)) = K.zero
      rw [e, sum_ext_mem (toSemi K) _ (fun _ => K.mul K.zero K.zero) (rng n) (fun j hj => by
        rw [hx'A j (LibBinom.mem_rng hj)]; show K.mul K.zero _ = _; lib_ring)]
      exact (sum_mul (toSemi K) K.zero (fun _ => K.zero) (rng n)).symm.trans (by show K.mul _ K.zero = K.zero; lib_ring))
      k0 (Nat.lt_of_lt_of_le hk0 (Nat.le_add_right _ _))
    apply hxk
    have : x' k0 = x k0 := by show cond (Nat.blt k0 (n + 1)) _ _ = _; rw [LibDetAlt.blt_true hk0]; rfl
    rw [← this]; exact hI

end LibDetRank

#print axioms LibDetRank.det_narrow
