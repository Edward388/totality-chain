/-
  lib/DetCol.lean — T46 shared library, cycle 333 (G11): column properties.

    cminor A j        the matrix with row j and column 0 deleted
    det_col_expand    det (n+1) A = Σ_j (−1)^j A_{j0} det n (cminor A j)       (first-column expansion)
    det_col_eq        0 if two columns are equal;   det_col_smul, det_col_add  multilinear in each column
  (From DetTrans.det_trans and the row theorems.)
  Lean 4 core only, no axioms.
-/
import lib.DetTrans

namespace LibDetCol
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetTrans

variable {R : Type} (K : CRing R)

def cminor (A : Nat → Nat → R) (j : Nat) : Nat → Nat → R := fun i k => A (cond (Nat.blt i j) i (i + 1)) (k + 1)

theorem tr (A : Nat → Nat → R) (n : Nat) : det K n (fun i j => A j i) = det K n A := det_trans K n A

/-- **First-column expansion.** -/
theorem det_col_expand (n : Nat) (A : Nat → Nat → R) :
    det K (n + 1) A = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A j 0)) (det K n (cminor A j))) (rng (n + 1)) := by
  rw [← tr K A (n + 1)]
  show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A j 0)) (det K n (minor (fun i j => A j i) j))) (rng (n + 1)) = _
  apply sum_ext (toSemi K); intro j
  rw [← tr K (cminor A j) n]
  rfl

/-- 0 if two columns are equal. -/
theorem det_col_eq (n : Nat) (A : Nat → Nat → R) (i k : Nat) (hik : i ≠ k) (hi : i < n) (hk : k < n)
    (h : ∀ r, A r i = A r k) : det K n A = K.zero := by
  rw [← tr K A n]
  exact LibDetRowOp.det_eq_rows' K n _ i k hik hi hk (fun r => h r)

/-- Multiply column k by c. -/
theorem det_col_smul (n : Nat) (A B : Nat → Nat → R) (k : Nat) (c : R) (hk : k < n)
    (h1 : ∀ r, B r k = K.mul c (A r k)) (h2 : ∀ r j, j ≠ k → B r j = A r j) : det K n B = K.mul c (det K n A) := by
  rw [← tr K A n, ← tr K B n]
  exact LibDetRow.det_row_smul K n _ _ k c hk (fun r => h1 r) (fun j r hj => h2 r j hj)

/-- Additivity in column k. -/
theorem det_col_add (n : Nat) (A B C : Nat → Nat → R) (k : Nat) (hk : k < n)
    (h1 : ∀ r, B r k = K.add (A r k) (C r k)) (h2 : ∀ r j, j ≠ k → B r j = A r j) (h3 : ∀ r j, j ≠ k → C r j = A r j) :
    det K n B = K.add (det K n A) (det K n C) := by
  rw [← tr K A n, ← tr K B n, ← tr K C n]
  exact LibDetRow.det_row_add K n _ _ _ k hk (fun r => h1 r) (fun j r hj => h2 r j hj) (fun j r hj => h3 r j hj)

end LibDetCol

#print axioms LibDetCol.det_col_expand
#print axioms LibDetCol.det_col_eq
#print axioms LibDetCol.det_col_smul
#print axioms LibDetCol.det_col_add

#print axioms LibDetCol.tr
