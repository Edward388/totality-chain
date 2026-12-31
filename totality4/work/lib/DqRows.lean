/-
  lib/DqRows.lean — T46 shared library, cycle 615 (G359b-2): derivative of the determinant = sum of row-replaced determinants.

  Any commutative ring, setRow A r v = A with row r replaced by v (DetDep):
    dq_rows      dq n A B 0 = Σ_{r<n} det(setRow A r (B r))
    dq_zero_row  if row r₀ of A is 0 then dq n A B 0 = det(setRow A r₀ (B r₀))
  Lean 4 core only, no axioms.
-/
import lib.DqId

namespace LibDqRows
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPert LibDetPert2 LibDetDep

variable {R : Type} (K : CRing R)

/-- **dq(A, B, 0) = Σ_r det(A with row r replaced by row r of B).** -/
theorem dq_rows : ∀ (n : Nat) (A B : Nat → Nat → R),
    dq K n A B K.zero = sum (toSemi K) (fun r => det K n (setRow A r (B r))) (rng n)
  | 0, _, _ => rfl
  | n + 1, A, B => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (det K n (minor (pl K A B K.zero) j))) (K.mul (A 0 j) (dq K n (minor A j) (minor B j) K.zero)))) (rng (n + 1))
      = _
    rw [LibDetKernel.sum_split0 K n (fun r => det K (n + 1) (setRow A r (B r)))]
    have h0 : det K (n + 1) (setRow A 0 (B 0)) = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor A j))) (rng (n + 1)) := rfl
    have hr : ∀ r, det K (n + 1) (setRow A (r + 1) (B (r + 1)))
        = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (setRow (minor A j) r (minor B j r)))) (rng (n + 1)) := fun r => rfl
    rw [h0, sum_ext (toSemi K) _ _ hr, sum_swap (toSemi K)]
    refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.add (K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor A j)))
        (sum (toSemi K) (fun r => K.mul (K.mul (sg K j) (A 0 j)) (det K n (setRow (minor A j) r (minor B j r)))) (rng n))) (fun j => by
      rw [show det K n (minor (pl K A B K.zero) j) = det K n (minor A j) from pl_zero K (minor A j) (minor B j) n, dq_rows n (minor A j) (minor B j)]
      rw [show sum (toSemi K) (fun r => K.mul (K.mul (sg K j) (A 0 j)) (det K n (setRow (minor A j) r (minor B j r)))) (rng n) = K.mul (K.mul (sg K j) (A 0 j)) (sum (toSemi K) (fun r => det K n (setRow (minor A j) r (minor B j r))) (rng n)) from (mul_sum (toSemi K) _ _ _).symm]
      show K.mul (sg K j) (K.add (K.mul (B 0 j) (det K n (minor A j))) (K.mul (A 0 j) (sum (toSemi K) (fun r => det K n (setRow (minor A j) r (minor B j r))) (rng n))))
        = K.add _ (K.mul (K.mul (sg K j) (A 0 j)) (sum (toSemi K) (fun r => det K n (setRow (minor A j) r (minor B j r))) (rng n)))
      generalize sum (toSemi K) (fun r => det K n (setRow (minor A j) r (minor B j r))) (rng n) = S
      generalize det K n (minor A j) = d; generalize sg K j = s
      lib_ring) _) ?_
    exact LibSum.sum_add (toSemi K) _ _ _

theorem beq_self (r : Nat) : Nat.beq r r = true := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

/-- **If row r₀ of A is 0 then dq(A, B, 0) = det(setRow A r₀ (B r₀)).** -/
theorem dq_zero_row (n : Nat) (A B : Nat → Nat → R) (r0 : Nat) (hr0 : r0 < n) (hz : ∀ k, A r0 k = K.zero) :
    dq K n A B K.zero = det K n (setRow A r0 (B r0)) := by
  rw [dq_rows]
  have hpick : ∀ r, r ∈ rng n → det K n (setRow A r (B r)) = K.mul (indK (toSemi K) (decide (r = r0))) (det K n (setRow A r (B r))) := by
    intro r hr
    cases Nat.decEq r r0 with
    | isTrue h => rw [decide_eq_true h]; show _ = K.mul K.one _; lib_ring
    | isFalse h =>
      rw [decide_eq_false h, LibDetRow.det_row_zero K n _ r0 hr0 (fun k => by
        show cond (Nat.beq r0 r) (B r k) (A r0 k) = K.zero
        rw [LibDetAlt.beq_ne (fun e => h e.symm)]; exact hz k)]
      show K.zero = K.mul K.zero K.zero; lib_ring
  rw [sum_ext_mem (toSemi K) _ _ _ hpick]
  exact LibDetKernel.pick_rng K n r0 hr0 (fun r => det K n (setRow A r (B r)))

end LibDqRows

#print axioms LibDqRows.dq_rows
#print axioms LibDqRows.dq_zero_row

#print axioms LibDqRows.beq_self
