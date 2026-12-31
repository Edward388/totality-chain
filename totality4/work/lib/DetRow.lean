/-
  lib/DetRow.lean — T46 shared library, cycle 272: properties with respect to an arbitrary row.

    det_row_zero    i < n, row i is 0 ⇒ det n A = 0
    det_row_smul    B is A with row i multiplied by c (i < n) ⇒ det n B = c · det n A
    det_row_add     only row i: B = A + C, other rows equal in all three ⇒ det B = det A + det C    (cycle 273, multilinearity)
  (Det has only the first row (det_row0_add, det_row0_smul); here row i is moved down to i − 1 via minor.)
  Lean 4 core only, no axioms.
-/
import lib.DetUpper

namespace LibDetRow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetUpper

variable {R : Type} (K : CRing R)

theorem sum_addK {A : Type} (f g : A → R) (l : List A) :
    sum (toSemi K) (fun a => K.add (f a) (g a)) l = K.add (sum (toSemi K) f l) (sum (toSemi K) g l) :=
  sum_add (toSemi K) f g l

/-- **Zero row ⇒ det = 0.** -/
theorem det_row_zero : ∀ (n : Nat) (A : Nat → Nat → R) (i : Nat), i < n → (∀ j, A i j = K.zero) → det K n A = K.zero
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, A, 0, _, h => by
    show sum (toSemi K) _ (rng (n + 1)) = K.zero
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j _ => by
      show K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)) = K.zero
      rw [h j]; lib_ring)]
    exact sum_zero (toSemi K) _
  | n + 1, A, i + 1, hi, h => by
    show sum (toSemi K) _ (rng (n + 1)) = K.zero
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j _ => by
      show K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)) = K.zero
      rw [det_row_zero n (minor A j) i (Nat.lt_of_succ_lt_succ hi) (fun k => h _)]; lib_ring)]
    exact sum_zero (toSemi K) _

/-- **Scalar multiple of row i.** -/
theorem det_row_smul : ∀ (n : Nat) (A B : Nat → Nat → R) (i : Nat) (c : R), i < n →
    (∀ j, B i j = K.mul c (A i j)) → (∀ r j, r ≠ i → B r j = A r j) → det K n B = K.mul c (det K n A)
  | 0, _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, A, B, 0, c, _, h1, h2 => by
    show sum (toSemi K) _ (rng (n + 1)) = K.mul c (sum (toSemi K) _ (rng (n + 1)))
    rw [show K.mul c (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (rng (n + 1)))
      = sum (toSemi K) (fun j => K.mul c (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)))) (rng (n + 1)) from mul_sum (toSemi K) _ _ _]
    apply sum_ext_mem (toSemi K); intro j _
    show K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j)) = K.mul c (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)))
    rw [h1 j, det_ext K n (minor B j) (minor A j) (fun r k _ _ => h2 (r + 1) _ (fun e => Nat.noConfusion e))]
    lib_ring
  | n + 1, A, B, i + 1, c, hi, h1, h2 => by
    show sum (toSemi K) _ (rng (n + 1)) = K.mul c (sum (toSemi K) _ (rng (n + 1)))
    rw [show K.mul c (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (rng (n + 1)))
      = sum (toSemi K) (fun j => K.mul c (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)))) (rng (n + 1)) from mul_sum (toSemi K) _ _ _]
    apply sum_ext_mem (toSemi K); intro j _
    show K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j)) = K.mul c (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)))
    rw [h2 0 j (fun e => Nat.noConfusion e),
      det_row_smul n (minor A j) (minor B j) i c (Nat.lt_of_succ_lt_succ hi) (fun k => h1 _)
        (fun r k hr => h2 (r + 1) _ (fun e => hr (Nat.succ.inj e)))]
    lib_ring

/-- **Additivity in row i.** -/
theorem det_row_add : ∀ (n : Nat) (A B C : Nat → Nat → R) (i : Nat), i < n →
    (∀ j, B i j = K.add (A i j) (C i j)) → (∀ r j, r ≠ i → B r j = A r j) → (∀ r j, r ≠ i → C r j = A r j) →
    det K n B = K.add (det K n A) (det K n C)
  | 0, _, _, _, _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, A, B, C, 0, _, h1, h2, h3 => by
    show sum (toSemi K) _ (rng (n + 1)) = K.add (sum (toSemi K) _ (rng (n + 1))) (sum (toSemi K) _ (rng (n + 1)))
    rw [← sum_addK K]
    apply sum_ext_mem (toSemi K); intro j _
    show K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j))
      = K.add (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (K.mul (K.mul (sg K j) (C 0 j)) (det K n (minor C j)))
    rw [h1 j, det_ext K n (minor B j) (minor A j) (fun r k _ _ => h2 (r + 1) _ (fun e => Nat.noConfusion e)),
      det_ext K n (minor C j) (minor A j) (fun r k _ _ => h3 (r + 1) _ (fun e => Nat.noConfusion e))]
    lib_ring
  | n + 1, A, B, C, i + 1, hi, h1, h2, h3 => by
    show sum (toSemi K) _ (rng (n + 1)) = K.add (sum (toSemi K) _ (rng (n + 1))) (sum (toSemi K) _ (rng (n + 1)))
    rw [← sum_addK K]
    apply sum_ext_mem (toSemi K); intro j _
    show K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j))
      = K.add (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (K.mul (K.mul (sg K j) (C 0 j)) (det K n (minor C j)))
    rw [h2 0 j (fun e => Nat.noConfusion e), h3 0 j (fun e => Nat.noConfusion e),
      det_row_add n (minor A j) (minor B j) (minor C j) i (Nat.lt_of_succ_lt_succ hi) (fun k => h1 _)
        (fun r k hr => h2 (r + 1) _ (fun e => hr (Nat.succ.inj e))) (fun r k hr => h3 (r + 1) _ (fun e => hr (Nat.succ.inj e)))]
    lib_ring

end LibDetRow

#print axioms LibDetRow.det_row_zero
#print axioms LibDetRow.det_row_smul
#print axioms LibDetRow.det_row_add

#print axioms LibDetRow.sum_addK
