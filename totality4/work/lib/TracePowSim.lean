/-
  lib/TracePowSim.lean — T46 shared library, cycle 497 (G159): traces of powers of a diagonalizable matrix.

  Any commutative ring, n×n, PQ = I, QP = I (within range):
    tr_conj      tr(P M Q) = tr M
    pow_conj     (PAQ)^k = P A^k Q                                  (entrywise)
    dg_pow       (diag α)^k = diag(α^k)                             (entrywise)
    tr_dg        tr diag β = Σ β_i
    tr_pow_diag  PAQ = diag α ⇒ tr A^k = Σ_{i<n} α_i^k
  Lean 4 core only, no axioms.
-/
import lib.DsumSim

namespace LibTracePowSim
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet

variable {R : Type} (K : CRing R) (n : Nat)

theorem mmul_assoc' (A B C : Nat → Nat → R) (i j : Nat) :
    mmul (toSemi K) n (mmul (toSemi K) n A B) C i j = mmul (toSemi K) n A (mmul (toSemi K) n B C) i j :=
  mmul_assoc (toSemi K) n A B C i j

theorem tr_conj (P M Q : Nat → Nat → R) (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j) :
    trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) = trace (toSemi K) n M := by
  have e1 : trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q)
      = trace (toSemi K) n (mmul (toSemi K) n P (mmul (toSemi K) n M Q)) :=
    sum_ext (toSemi K) _ _ (fun i => mmul_assoc' K n P M Q i i) _
  rw [e1]
  refine Eq.trans (trace_comm (toSemi K) n P (mmul (toSemi K) n M Q)) ?_
  apply sum_ext_mem (toSemi K); intro i hi
  show mmul (toSemi K) n (mmul (toSemi K) n M Q) P i i = M i i
  rw [mmul_assoc' K n M Q P i i]
  refine Eq.trans (LibAdj.mmul_congr_r K n M _ (idM K) i i (fun l hl => hQP l i hl (LibBinom.mem_rng hi))) ?_
  exact mmul_ident_r (toSemi K) n M i (LibBinom.mem_rng hi)

theorem pow_conj (P A Q : Nat → Nat → R) (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j) :
    ∀ k i j, i < n → j < n →
      mpow (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) k i j
        = mmul (toSemi K) n (mmul (toSemi K) n P (mpow (toSemi K) n A k)) Q i j
  | 0, i, j, hi, hj => by
    show idM K i j = _
    rw [← hPQ i j hi hj]
    apply LibAdj.mmul_congr_l K n; intro l hl
    exact (mmul_ident_r (toSemi K) n P i hl).symm
  | k + 1, i, j, hi, hj => by
    show mmul (toSemi K) n (mpow (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) k) (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) i j
      = mmul (toSemi K) n (mmul (toSemi K) n P (mmul (toSemi K) n (mpow (toSemi K) n A k) A)) Q i j
    have hq : ∀ l, l < n → mmul (toSemi K) n Q (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) l j
        = mmul (toSemi K) n A Q l j := by
      intro l hl
      refine Eq.trans (mmul_assoc' K n Q (mmul (toSemi K) n P A) Q l j).symm ?_
      apply LibAdj.mmul_congr_l K n; intro c hc
      refine Eq.trans (mmul_assoc' K n Q P A l c).symm ?_
      refine Eq.trans (LibAdj.mmul_congr_l K n _ (idM K) A l c (fun d hd => hQP l d hl hd)) ?_
      exact mmul_ident_l (toSemi K) n A hl c
    refine Eq.trans (LibAdj.mmul_congr_l K n _ (mmul (toSemi K) n (mmul (toSemi K) n P (mpow (toSemi K) n A k)) Q) _ i j
      (fun l hl => pow_conj P A Q hPQ hQP k i l hi hl)) ?_
    refine Eq.trans (mmul_assoc' K n _ Q (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) i j) ?_
    refine Eq.trans (LibAdj.mmul_congr_r K n _ _ (mmul (toSemi K) n A Q) i j hq) ?_
    refine Eq.trans (mmul_assoc' K n (mmul (toSemi K) n P (mpow (toSemi K) n A k)) A Q i j).symm ?_
    apply LibAdj.mmul_congr_l K n; intro l _
    exact mmul_assoc' K n P (mpow (toSemi K) n A k) A i l

theorem dg_pow (α : Nat → R) : ∀ k i j, i < n → j < n → mpow (toSemi K) n (dg K α) k i j = dg K (fun i => pw K (α i) k) i j
  | 0, i, j, _, _ => by show idM K i j = K.mul K.one (idM K i j); lib_ring
  | k + 1, i, j, hi, hj => by
    show sum (toSemi K) (fun l => K.mul (mpow (toSemi K) n (dg K α) k i l) (K.mul (α j) (idM K l j))) (rng n)
      = K.mul (K.mul (pw K (α j) k) (α j)) (idM K i j)
    rw [sum_ext_mem (toSemi K) _ (fun l => K.mul (indK (toSemi K) (decide (l = j))) (K.mul (mpow (toSemi K) n (dg K α) k i l) (α j))) (rng n)
      (fun l hl => by
        show _ = K.mul (indK (toSemi K) (decide (l = j))) _
        show K.mul _ (K.mul (α j) (indK (toSemi K) (decide (l = j)))) = _; lib_ring)]
    rw [LibDetKernel.pick_rng K n j hj, dg_pow α k i j hi hj]
    show K.mul (K.mul (pw K (α j) k) (idM K i j)) (α j) = _; lib_ring

theorem mpow_congr (M M' : Nat → Nat → R) (h : ∀ i j, i < n → j < n → M i j = M' i j) :
    ∀ k i j, i < n → j < n → mpow (toSemi K) n M k i j = mpow (toSemi K) n M' k i j
  | 0, _, _, _, _ => rfl
  | k + 1, i, j, hi, hj => by
    show mmul (toSemi K) n (mpow (toSemi K) n M k) M i j = mmul (toSemi K) n (mpow (toSemi K) n M' k) M' i j
    refine Eq.trans (LibAdj.mmul_congr_l K n _ (mpow (toSemi K) n M' k) M i j (fun l hl => mpow_congr M M' h k i l hi hl)) ?_
    exact LibAdj.mmul_congr_r K n _ M M' i j (fun l hl => h l j hl hj)

theorem tr_dg (β : Nat → R) : trace (toSemi K) n (dg K β) = sum (toSemi K) β (rng n) :=
  sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (β i) (indK (toSemi K) (decide (i = i))) = β i
    rw [decide_eq_true rfl]; show K.mul (β i) K.one = β i; lib_ring) _

/-- **PAQ = diag α ⇒ tr A^k = Σ α_i^k.** -/
theorem tr_pow_diag (P A Q : Nat → Nat → R) (α : Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j)
    (hD : ∀ i j, i < n → j < n → mmul (toSemi K) n (mmul (toSemi K) n P A) Q i j = dg K α i j) (k : Nat) :
    trace (toSemi K) n (mpow (toSemi K) n A k) = sum (toSemi K) (fun i => pw K (α i) k) (rng n) := by
  rw [← tr_conj K n P (mpow (toSemi K) n A k) Q hQP]
  have e : trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P (mpow (toSemi K) n A k)) Q)
      = trace (toSemi K) n (mpow (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) k) :=
    sum_ext_mem (toSemi K) _ _ _ (fun i hi =>
      (pow_conj K n P A Q hPQ hQP k i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi)).symm)
  rw [e]
  have e2 : trace (toSemi K) n (mpow (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) k)
      = trace (toSemi K) n (mpow (toSemi K) n (dg K α) k) :=
    sum_ext_mem (toSemi K) _ _ _ (fun i hi =>
      mpow_congr K n _ (dg K α) hD k i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi))
  rw [e2]
  have e3 : trace (toSemi K) n (mpow (toSemi K) n (dg K α) k) = trace (toSemi K) n (dg K (fun i => pw K (α i) k)) :=
    sum_ext_mem (toSemi K) _ _ _ (fun i hi => dg_pow K n α k i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi))
  rw [e3, tr_dg]

end LibTracePowSim

#print axioms LibTracePowSim.tr_conj
#print axioms LibTracePowSim.pow_conj
#print axioms LibTracePowSim.dg_pow
#print axioms LibTracePowSim.tr_pow_diag

#print axioms LibTracePowSim.mmul_assoc'
#print axioms LibTracePowSim.mpow_congr
#print axioms LibTracePowSim.tr_dg
