/-
  lib/D2Rows.lean — T46 shared library, cycle 627 (G396a): second-order perturbation coefficient = sum of two-row-replaced determinants.

  Any commutative ring (DetPoly.D):
    D2_rows   D₂(A, B, 0) = Σ_{r<n} Σ_{s<n} [r < s] · det(A with rows r, s replaced by those of B)
  Lean 4 core only, no axioms.
-/
import lib.ZPerm

namespace LibD2Rows
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPoly LibDetDep LibCharCoef LibTwoRow

variable {R : Type} (K : CRing R)

def T2 (n : Nat) (A B : Nat → Nat → R) : R :=
  sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s)))
    (det K n (S2 A r s (B r) (B s)))) (rng n)) (rng n)

theorem D2_rows : ∀ (n : Nat) (A B : Nat → Nat → R), D K 2 n A B K.zero = T2 K n A B
  | 0, _, _ => rfl
  | n + 1, A, B => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K 1 n (minor A j) (minor B j) K.zero)) (K.mul (A 0 j) (D K 2 n (minor A j) (minor B j) K.zero)))) (rng (n + 1))
      = T2 K (n + 1) A B
    unfold T2
    conv => rhs; rw [LibDetKernel.sum_split0 K n, LibDetKernel.sum_split0 K n (fun s => K.mul (indK (toSemi K) (decide (0 < s))) (det K (n + 1) (S2 A 0 s (B 0) (B s))))]
    -- the r = 0, s = 0 term is 0
    have h00 : K.mul (indK (toSemi K) (decide (0 < 0))) (det K (n + 1) (S2 A 0 0 (B 0) (B 0))) = K.zero := by
      rw [decide_eq_false (Nat.lt_irrefl 0)]; exact DetChain.zero_mul' K _
    -- r = 0, s = s'+1: first row is B 0
    have h0s : sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (0 < s + 1))) (det K (n + 1) (S2 A 0 (s + 1) (B 0) (B (s + 1))))) (rng n)
        = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (sum (toSemi K) (fun s => det K n (setRow (minor A j) s (minor B j s))) (rng n))) (rng (n + 1)) := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun s => sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (det K n (setRow (minor A j) s (minor B j s)))) (rng (n + 1))) (fun s => by
        rw [decide_eq_true (Nat.succ_pos s)]
        show K.mul K.one (det K (n + 1) (S2 A 0 (s + 1) (B 0) (B (s + 1)))) = _
        refine Eq.trans (K.one_mul _) ?_
        rfl) _) ?_
      rw [sum_swap (toSemi K)]
      exact sum_ext (toSemi K) _ _ (fun j => (mul_sum (toSemi K) _ _ _).symm) _
    -- the r = r'+1, s = 0 term is 0
    have hr0 : ∀ r, K.mul (indK (toSemi K) (decide (r + 1 < 0))) (det K (n + 1) (S2 A (r + 1) 0 (B (r + 1)) (B 0))) = K.zero := by
      intro r; rw [decide_eq_false (Nat.not_lt_zero _)]; exact DetChain.zero_mul' K _
    -- r = r'+1, s = s'+1: first row is A 0
    have hrs : sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r + 1 < s + 1)))
          (det K (n + 1) (S2 A (r + 1) (s + 1) (B (r + 1)) (B (s + 1))))) (rng n)) (rng n)
        = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (T2 K n (minor A j) (minor B j))) (rng (n + 1)) := by
      unfold T2
      refine Eq.trans (sum_ext (toSemi K) _ (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun j =>
          K.mul (K.mul (sg K j) (A 0 j)) (K.mul (indK (toSemi K) (decide (r < s))) (det K n (S2 (minor A j) r s (minor B j r) (minor B j s))))) (rng (n + 1))) (rng n)) (fun r =>
        sum_ext (toSemi K) _ _ (fun s => by
          rw [LibGS.decide_congr (p := r + 1 < s + 1) (q := r < s) Nat.lt_of_succ_lt_succ Nat.succ_lt_succ]
          refine Eq.trans (mul_sum (toSemi K) _ (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (S2 (minor A j) r s (minor B j r) (minor B j s)))) _) ?_
          exact sum_ext (toSemi K) _ _ (fun j => by
            show K.mul (indK (toSemi K) (decide (r < s))) (K.mul (K.mul (sg K j) (A 0 j)) _) = _
            generalize indK (toSemi K) (decide (r < s)) = d; generalize det K n (S2 (minor A j) r s (minor B j r) (minor B j s)) = q
            generalize sg K j = g; generalize A 0 j = a; lib_ring) _) _) _) ?_
      refine Eq.trans (sum_ext (toSemi K) _ _ (fun r => sum_swap (toSemi K) _ _ _) _) ?_
      rw [sum_swap (toSemi K)]
      apply sum_ext (toSemi K); intro j
      refine Eq.trans (sum_ext (toSemi K) _ _ (fun r => (mul_sum (toSemi K) _ _ _).symm) _) ?_
      exact (mul_sum (toSemi K) _ _ _).symm
    rw [h00, h0s, sum_ext (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r + 1 < s))) (det K (n + 1) (S2 A (r + 1) s (B (r + 1)) (B s)))) (rng (n + 1)))
        (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r + 1 < s + 1))) (det K (n + 1) (S2 A (r + 1) (s + 1) (B (r + 1)) (B (s + 1))))) (rng n)) (fun r => by
          rw [LibDetKernel.sum_split0 K n, hr0 r]; generalize sum (toSemi K) _ (rng n) = S; lib_ring), hrs]
    refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.add (K.mul (K.mul (sg K j) (B 0 j)) (sum (toSemi K) (fun s => det K n (setRow (minor A j) s (minor B j s))) (rng n)))
        (K.mul (K.mul (sg K j) (A 0 j)) (T2 K n (minor A j) (minor B j)))) (fun j => by
      rw [D1_dq, LibDqRows.dq_rows, D2_rows n]
      generalize sum (toSemi K) (fun s => det K n (setRow (minor A j) s (minor B j s))) (rng n) = S
      generalize T2 K n (minor A j) (minor B j) = T; generalize sg K j = g; generalize B 0 j = b; generalize A 0 j = a
      lib_ring) _) ?_
    refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
    generalize sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (sum (toSemi K) (fun s => det K n (setRow (minor A j) s (minor B j s))) (rng n))) (rng (n + 1)) = X
    generalize sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (T2 K n (minor A j) (minor B j))) (rng (n + 1)) = Y
    show K.add X Y = _; lib_ring

end LibD2Rows

#print axioms LibD2Rows.D2_rows
