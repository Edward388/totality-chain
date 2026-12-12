/-
  lib/MinorIndep.lean — T46 shared library (a nonzero minor makes rows independent):
    rows_indep      over a commutative ring without zero divisors: A an n × n matrix with det A ≠ 0,
                    Σ_{i<n} c_i A_{ik} = 0 for all k < n  ⇒  c_j = 0 for all j < n
    cols_indep      the same for columns (Σ_k A_{ik} c_k = 0)
  The rank certificate "rank ≥ r": pick r rows and r columns of an integer matrix with nonzero minor; any relation
  among those rows restricted to those columns is trivial (agent1 T21: rank_ℚ of relation matrices).
  Proof: multiply the relation by adj A (A·adj A = det A · I, LibAdj.adj_right) and use associativity.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Adjugate
import lib.Binom

namespace LibMinorIndep
open DetChain LibRing LibSum LibSemi LibMat LibDet LibAdj

variable {R : Type} (K : CRing R)

/-- **Nonzero determinant: the rows are independent.** -/
theorem rows_indep (hz : NoZD K) (n : Nat) (A : Nat → Nat → R) (c : Nat → R) (hd : det K n A ≠ K.zero)
    (hrel : ∀ k, k < n → sum (toSemi K) (fun i => K.mul (c i) (A i k)) (rng n) = K.zero) :
    ∀ j, j < n → c j = K.zero := by
  intro j hj
  let C : Nat → Nat → R := fun _ i => c i
  have hL : mmul (toSemi K) n (mmul (toSemi K) n C A) (adj K n A) 0 j = K.zero := by
    show sum (toSemi K) (fun k => K.mul (mmul (toSemi K) n C A 0 k) (adj K n A k j)) (rng n) = K.zero
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng n) (fun k hk => by
      show K.mul (sum (toSemi K) (fun i => K.mul (c i) (A i k)) (rng n)) (adj K n A k j) = K.zero
      rw [hrel k (LibBinom.mem_rng hk)]
      exact (toSemi K).zero_mul _)]
    exact sum_zero (toSemi K) (rng n)
  have hR : mmul (toSemi K) n C (mmul (toSemi K) n A (adj K n A)) 0 j = K.mul (c j) (det K n A) := by
    show sum (toSemi K) (fun i => K.mul (c i) (mmul (toSemi K) n A (adj K n A) i j)) (rng n) = _
    rw [sum_ext_mem (toSemi K) _ (fun i => K.mul (K.mul (c i) (idM K i j)) (det K n A)) (rng n) (fun i hi => by
      show K.mul (c i) (mmul (toSemi K) n A (adj K n A) i j) = K.mul (K.mul (c i) (idM K i j)) (det K n A)
      rw [adj_right K n A i j (LibBinom.mem_rng hi) hj]
      exact (K.mul_assoc _ _ _).symm)]
    have hI : sum (toSemi K) (fun i => K.mul (c i) (idM K i j)) (rng n) = c j :=
      mmul_ident_r (toSemi K) n C 0 hj
    refine (sum_mul (toSemi K) (det K n A) (fun i => K.mul (c i) (idM K i j)) (rng n)).symm.trans ?_
    show K.mul (sum (toSemi K) (fun i => K.mul (c i) (idM K i j)) (rng n)) (det K n A) = _
    rw [hI]
  have h := (hL.symm.trans (mmul_assoc (toSemi K) n C A (adj K n A) 0 j)).trans hR
  cases hz (c j) (det K n A) h.symm with
  | inl e => exact e
  | inr e => exact (hd e).elim

/-- **Nonzero determinant: the columns are independent.** -/
theorem cols_indep (hz : NoZD K) (n : Nat) (A : Nat → Nat → R) (c : Nat → R)
    (hd : det K n (fun i k => A k i) ≠ K.zero)
    (hrel : ∀ i, i < n → sum (toSemi K) (fun k => K.mul (c k) (A i k)) (rng n) = K.zero) :
    ∀ j, j < n → c j = K.zero :=
  rows_indep K hz n (fun i k => A k i) c hd hrel

end LibMinorIndep

#print axioms LibMinorIndep.rows_indep
#print axioms LibMinorIndep.cols_indep
