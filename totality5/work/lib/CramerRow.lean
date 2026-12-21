/-
  lib/CramerRow.lean — T46 shared library, cycle 286: Cramer's rule (row form).

    det_setRow_comb   det (A with row k := Σ_{i<m} x_i·(row i)) = Σ_{i<m} x_i · det (A with row k := row i)
    cramer_row        b = Σ_{i<n} x_i·(row i) ⇒ det (A with row k := b) = x_k · det A      (k < n)
    indep_of_det      NoZD, det A ≠ 0, Σ x_i·(row i) = 0 ⇒ all x_k = 0             (cycle 287)
    unique_sol        NoZD, det A ≠ 0, x A = y A ⇒ x = y (k < n)
  (The solution x_k of x A = b via det: if det A is invertible, x_k = det(A_k) / det A. Built on DetRow (multilinear) + DetRowOp (two equal rows).)
  Lean 4 core only, no axioms.
-/
import lib.DetDep
import lib.LegHasse

namespace LibCramerRow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetRow LibDetRowOp LibDetDep LibDetAlt

variable {R : Type} (K : CRing R)

theorem det_setRow_comb (n : Nat) (A : Nat → Nat → R) (k : Nat) (hk : k < n) (x : Nat → R) :
    ∀ m, det K n (setRow A k (fun j => comb K A x m j))
      = sum (toSemi K) (fun i => K.mul (x i) (det K n (setRow A k (A i)))) (rng m)
  | 0 => by
    show det K n (setRow A k (fun j => K.zero)) = K.zero
    exact det_row_zero K n _ k hk (fun j => setRow_k A k _ j)
  | m + 1 => by
    rw [sum_rng_succ, ← det_setRow_comb n A k hk x m]
    have hsm : det K n (setRow A k (fun j => K.mul (x m) (A m j))) = K.mul (x m) (det K n (setRow A k (A m))) :=
      det_row_smul K n (setRow A k (A m)) _ k (x m) hk (fun j => by rw [setRow_k, setRow_k])
        (fun r j hr => by rw [setRow_o A k _ r j hr, setRow_o A k _ r j hr])
    rw [← hsm]
    exact det_row_add K n (setRow A k (fun j => comb K A x m j)) _ (setRow A k (fun j => K.mul (x m) (A m j))) k hk
      (fun j => by rw [setRow_k, setRow_k, setRow_k]; unfold comb; rw [sum_rng_succ]; rfl)
      (fun r j hr => by rw [setRow_o A k _ r j hr, setRow_o A k _ r j hr])
      (fun r j hr => by rw [setRow_o A k _ r j hr, setRow_o A k _ r j hr])

/-- **Cramer (row form).** -/
theorem cramer_row (n : Nat) (A : Nat → Nat → R) (k : Nat) (hk : k < n) (x : Nat → R) (b : Nat → R)
    (hb : ∀ j, b j = comb K A x n j) : det K n (setRow A k b) = K.mul (x k) (det K n A) := by
  rw [det_ext K n (setRow A k b) (setRow A k (fun j => comb K A x n j)) (fun r j _ _ => by
      cases Nat.decEq r k with
      | isTrue e => rw [e, setRow_k, setRow_k, hb]
      | isFalse e => rw [setRow_o A k _ r j e, setRow_o A k _ r j e]),
    det_setRow_comb K n A k hk x n]
  rw [LibLegHasse.sum_single K _ k n hk (fun i hi hne => by
    rw [det_eq_rows' K n (setRow A k (A i)) i k hne hi hk (fun j => by rw [setRow_o A k _ i j hne, setRow_k])]; lib_ring)]
  rw [det_ext K n (setRow A k (A k)) A (fun r j _ _ => by
    cases Nat.decEq r k with
    | isTrue e => rw [e, setRow_k]
    | isFalse e => rw [setRow_o A k _ r j e])]

/-- **det ≠ 0 ⇒ the rows are linearly independent.** -/
theorem indep_of_det (hK : NoZD K) (n : Nat) (A : Nat → Nat → R) (hA : det K n A ≠ K.zero) (x : Nat → R)
    (h0 : ∀ j, comb K A x n j = K.zero) (k : Nat) (hk : k < n) : x k = K.zero := by
  have e := cramer_row K n A k hk x (fun _ => K.zero) (fun j => (h0 j).symm)
  rw [det_row_zero K n _ k hk (fun j => setRow_k A k _ j)] at e
  cases hK _ _ e.symm with
  | inl h => exact h
  | inr h => exact absurd h hA

/-- **Uniqueness of the solution.** -/
theorem unique_sol (hK : NoZD K) (n : Nat) (A : Nat → Nat → R) (hA : det K n A ≠ K.zero) (x y : Nat → R)
    (h : ∀ j, comb K A x n j = comb K A y n j) (k : Nat) (hk : k < n) : x k = y k := by
  have hz := indep_of_det K hK n A hA (fun i => K.add (x i) (K.neg (y i))) (fun j => by
    have e : comb K A (fun i => K.add (x i) (K.neg (y i))) n j = K.add (comb K A x n j) (K.neg (comb K A y n j)) := by
      unfold comb
      rw [← sum_neg K, ← LibDetRow.sum_addK K]
      apply sum_ext (toSemi K); intro i
      show K.mul (K.add (x i) (K.neg (y i))) (A i j) = K.add (K.mul (x i) (A i j)) (K.neg (K.mul (y i) (A i j))); lib_ring
    rw [e, h j]; lib_ring) k hk
  have : x k = K.add (K.add (x k) (K.neg (y k))) (y k) := by lib_ring
  rw [this, hz]; lib_ring

end LibCramerRow

#print axioms LibCramerRow.det_setRow_comb
#print axioms LibCramerRow.cramer_row
#print axioms LibCramerRow.indep_of_det
#print axioms LibCramerRow.unique_sol
