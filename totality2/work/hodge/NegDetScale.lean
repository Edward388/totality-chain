/-
  hodge/NegDetScale — G529b-a3 (towards det H from V·H = D·W): scaling every row r < n of a matrix by c r
  multiplies the determinant by Π_{r<n} c r.

    prodC        Π_{r<k} c r
    scaleUpTo    rows r < k scaled by c r, the others unchanged
    det_scale_k  det n (scaleUpTo k) = prodC k · det n A   (k ≤ n)
    det_scale    B r j = c r · A r j for r < n  ⇒  det n B = prodC n · det n A

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetRow

namespace NegDetScale
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetRow

variable {R : Type} (K : CRing R)

/-- Product of the first k scalars. -/
def prodC (c : Nat → R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (prodC c k) (c k)

/-- The matrix A with its rows r < k scaled by c r. -/
def scaleUpTo (c : Nat → R) (A : Nat → Nat → R) (k : Nat) : Nat → Nat → R :=
  fun r j => if r < k then K.mul (c r) (A r j) else A r j

theorem ite_t {α : Type} {c : Prop} [inst : Decidable c] (a b : α) (h : c) : @ite α c inst a b = a :=
  match inst with
  | isTrue _ => rfl
  | isFalse hn => absurd h hn

theorem ite_f {α : Type} {c : Prop} [inst : Decidable c] (a b : α) (h : ¬ c) : @ite α c inst a b = b :=
  match inst with
  | isTrue hc => absurd hc h
  | isFalse _ => rfl

theorem not_lt_of_le' {a b : Nat} (h : b ≤ a) : ¬ a < b := fun h' => Nat.lt_irrefl a (Nat.lt_of_lt_of_le h' h)

/-- Scaling the rows r < k, one row at a time. -/
theorem det_scale_k (n : Nat) (c : Nat → R) (A : Nat → Nat → R) :
    ∀ k, k ≤ n → det K n (scaleUpTo K c A k) = K.mul (prodC K c k) (det K n A)
  | 0, _ => by
    have e : det K n (scaleUpTo K c A 0) = det K n A :=
      det_ext K n _ _ (fun i j _ _ => ite_f _ _ (Nat.not_lt_zero i))
    rw [e]
    show det K n A = K.mul K.one (det K n A)
    generalize det K n A = d
    lib_ring
  | k + 1, hk => by
    have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    have ih := det_scale_k n c A k (Nat.le_of_lt hkn)
    have h1 : ∀ j, scaleUpTo K c A (k + 1) k j = K.mul (c k) (scaleUpTo K c A k k j) := fun j => by
      show (if k < k + 1 then K.mul (c k) (A k j) else A k j) = K.mul (c k) (if k < k then K.mul (c k) (A k j) else A k j)
      rw [ite_t _ _ (Nat.lt_succ_self k), ite_f _ _ (Nat.lt_irrefl k)]
    have h2 : ∀ r j, r ≠ k → scaleUpTo K c A (k + 1) r j = scaleUpTo K c A k r j := fun r j hr => by
      show (if r < k + 1 then K.mul (c r) (A r j) else A r j) = (if r < k then K.mul (c r) (A r j) else A r j)
      cases Nat.lt_or_ge r (k + 1) with
      | inl hlt =>
        cases Nat.lt_or_ge r k with
        | inl hrk => rw [ite_t _ _ hlt, ite_t _ _ hrk]
        | inr hge => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge) hr
      | inr hge =>
        rw [ite_f _ _ (not_lt_of_le' hge), ite_f _ _ (not_lt_of_le' (Nat.le_of_succ_le hge))]
    rw [det_row_smul K n (scaleUpTo K c A k) (scaleUpTo K c A (k + 1)) k (c k) hkn h1 h2, ih]
    show K.mul (c k) (K.mul (prodC K c k) (det K n A)) = K.mul (K.mul (prodC K c k) (c k)) (det K n A)
    generalize det K n A = d
    generalize prodC K c k = p
    generalize c k = x
    lib_ring

/-- **Row scaling.** If row r of B is c r times row r of A for every r < n, then det B = (Π_{r<n} c r) · det A. -/
theorem det_scale (n : Nat) (c : Nat → R) (A B : Nat → Nat → R)
    (hB : ∀ r j, r < n → B r j = K.mul (c r) (A r j)) :
    det K n B = K.mul (prodC K c n) (det K n A) := by
  have e : det K n B = det K n (scaleUpTo K c A n) :=
    det_ext K n _ _ (fun i j hi _ => (hB i j hi).trans (ite_t _ _ hi).symm)
  rw [e]
  exact det_scale_k K n c A n (Nat.le_refl n)

end NegDetScale

#print axioms NegDetScale.ite_t
#print axioms NegDetScale.ite_f
#print axioms NegDetScale.not_lt_of_le'
#print axioms NegDetScale.det_scale_k
#print axioms NegDetScale.det_scale
