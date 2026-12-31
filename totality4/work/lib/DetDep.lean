/-
  lib/DetDep.lean — T46 shared library, cycle 281: linearly dependent rows ⇒ det = 0.

    setRow A k v       the matrix with row k replaced by v
    det_sub_comb       subtracting Σ_{i<m} c_i·(row i) from row k leaves det unchanged (c_k = 0)
    det_dep            row k = Σ_{i<n} c_i·(row i), c_k = 0 ⇒ det = 0
  (DetRowOp.det_row_op m times, then a zero row (DetRow.det_row_zero).)
  Lean 4 core only, no axioms.
-/
import lib.DetRowOp

namespace LibDetDep
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetRow LibDetRowOp LibDetAlt

variable {R : Type} (K : CRing R)

def setRow (A : Nat → Nat → R) (k : Nat) (v : Nat → R) : Nat → Nat → R := fun r j => cond (Nat.beq r k) (v j) (A r j)

theorem setRow_k (A : Nat → Nat → R) (k : Nat) (v : Nat → R) (j : Nat) : setRow A k v k j = v j := by
  unfold setRow; rw [LibMod.beq_self]; rfl
theorem setRow_o (A : Nat → Nat → R) (k : Nat) (v : Nat → R) (r j : Nat) (h : r ≠ k) : setRow A k v r j = A r j := by
  unfold setRow; rw [beq_ne h]; rfl

/-- Σ_{i<m} c_i A i j. -/
def comb (A : Nat → Nat → R) (c : Nat → R) (m j : Nat) : R := sum (toSemi K) (fun i => K.mul (c i) (A i j)) (rng m)

/-- **Subtracting Σ_{i<m} c_i (row i) from row k leaves det unchanged.** -/
theorem det_sub_comb (n : Nat) (A : Nat → Nat → R) (k : Nat) (hk : k < n) (c : Nat → R) (hck : c k = K.zero) :
    ∀ m, m ≤ n → det K n (setRow A k (fun j => K.add (A k j) (K.neg (comb K A c m j)))) = det K n A
  | 0, _ => det_ext K n _ _ (fun r j _ _ => by
      cases Nat.decEq r k with
      | isTrue e => rw [e, setRow_k]; show K.add (A k j) (K.neg K.zero) = A k j; lib_ring
      | isFalse e => exact setRow_o A k _ r j e)
  | m + 1, hm => by
    have ih := det_sub_comb n A k hk c hck m (Nat.le_of_succ_le hm)
    rw [← ih]
    cases Nat.decEq m k with
    | isTrue e =>
      -- c_m = c_k = 0: same matrix
      apply det_ext K n; intro r j _ _
      cases Nat.decEq r k with
      | isTrue e2 =>
        rw [e2, setRow_k, setRow_k]; unfold comb; rw [sum_rng_succ, e, hck]
        show K.add (A k j) (K.neg (K.add _ (K.mul K.zero (A k j)))) = _; lib_ring
      | isFalse e2 => rw [setRow_o A k _ r j e2, setRow_o A k _ r j e2]
    | isFalse e =>
      refine det_row_op K n (setRow A k (fun j => K.add (A k j) (K.neg (comb K A c m j)))) _ m k (K.neg (c m)) e
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm) hk (fun j => ?_) (fun r j hr => ?_)
      · rw [setRow_k, setRow_k, setRow_o A k _ m j e]; unfold comb; rw [sum_rng_succ]
        show K.add (A k j) (K.neg (K.add (sum (toSemi K) (fun i => K.mul (c i) (A i j)) (rng m)) (K.mul (c m) (A m j))))
          = K.add (K.add (A k j) (K.neg (sum (toSemi K) (fun i => K.mul (c i) (A i j)) (rng m)))) (K.mul (K.neg (c m)) (A m j))
        lib_ring
      · rw [setRow_o A k _ r j hr, setRow_o A k _ r j hr]

/-- **If row k is a linear combination of the other rows then det = 0.** -/
theorem det_dep (n : Nat) (A : Nat → Nat → R) (k : Nat) (hk : k < n) (c : Nat → R) (hck : c k = K.zero)
    (h : ∀ j, A k j = comb K A c n j) : det K n A = K.zero := by
  rw [← det_sub_comb K n A k hk c hck n (Nat.le_refl n)]
  exact det_row_zero K n _ k hk (fun j => by rw [setRow_k, h j]; lib_ring)

end LibDetDep

#print axioms LibDetDep.det_sub_comb
#print axioms LibDetDep.det_dep

#print axioms LibDetDep.setRow_k
#print axioms LibDetDep.setRow_o
