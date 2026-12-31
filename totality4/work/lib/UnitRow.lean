/-
  lib/UnitRow.lean — T46 shared library, cycle 699 (G567): det of a matrix whose row r is the unit vector e_c (G466 split 2).

    swR, moveR     move row r to the top (the rest 0..r−1 shift down one), det (moveR r A) = (−1)^r det A
    moveC          move column c to the front (via transpose), factor (−1)^c in det
    del r c A      matrix with row r and column c deleted
    det_unit_row   row r of A = e_c ⇒ det_{n+1} A = (−1)^{r+c} det_n (del r c A)
  Lean 4 core only, no axioms.
-/
import lib.RowSubsets
import lib.DetAlt3
import lib.DetTrans

namespace LibUnitRow
open DetChain LibRing LibDet LibRowSubsets

variable {R : Type} (K : CRing R)

def swR (A : Nat → Nat → R) (i : Nat) : Nat → Nat → R := LibDetAlt3.setR A i (A (i + 1)) (A i)

def moveR : Nat → (Nat → Nat → R) → (Nat → Nat → R)
  | 0, A => A
  | r + 1, A => moveR r (swR A r)

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem det_moveR (n : Nat) : ∀ (r : Nat) (A : Nat → Nat → R), r < n → det K n (moveR r A) = K.mul (sg K r) (det K n A)
  | 0, A, _ => by show det K n A = K.mul K.one _; lib_ring
  | r + 1, A, h => by
    show det K n (moveR r (swR A r)) = _
    rw [det_moveR n r (swR A r) (Nat.lt_of_succ_lt h)]
    show K.mul (sg K r) (det K n (LibDetAlt3.setR A r (A (r + 1)) (A r))) = K.mul (K.mul (sg K r) (K.neg K.one)) (det K n A)
    rw [LibDetAlt3.det_swap_adj K A n r h]
    generalize sg K r = s; generalize det K n A = d; lib_ring

theorem moveR_zero : ∀ (r : Nat) (A : Nat → Nat → R) (j : Nat), moveR r A 0 j = A r j
  | 0, _, _ => rfl
  | r + 1, A, j => by
    show moveR r (swR A r) 0 j = _
    rw [moveR_zero r]
    show cond (Nat.beq r r) _ _ = _; rw [beq_self]; rfl

theorem moveR_succ : ∀ (r : Nat) (A : Nat → Nat → R) (i j : Nat), moveR r A (i + 1) j = cond (Nat.blt i r) (A i j) (A (i + 1) j)
  | 0, A, i, j => by show A (i + 1) j = cond (Nat.blt i 0) _ _; rw [blt_false (Nat.zero_le i)]; rfl
  | r + 1, A, i, j => by
    show moveR r (swR A r) (i + 1) j = _
    rw [moveR_succ r]
    cases Nat.lt_or_ge i r with
    | inl h =>
      rw [blt_true h, blt_true (Nat.lt_succ_of_lt h)]
      show cond (Nat.beq i r) _ (cond (Nat.beq i (r + 1)) _ _) = _
      rw [beq_ne (Nat.ne_of_lt h), beq_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt h))]; rfl
    | inr h =>
      rw [blt_false h]
      cases Nat.decEq i r with
      | isTrue e =>
        subst e
        rw [blt_true (Nat.lt_succ_self i)]
        show cond (Nat.beq (i + 1) i) _ (cond (Nat.beq (i + 1) (i + 1)) _ _) = _
        rw [beq_ne (Nat.succ_ne_self i), beq_self]; rfl
      | isFalse e =>
        have hri : r < i := Nat.lt_of_le_of_ne h (fun e' => e e'.symm)
        rw [blt_false (Nat.succ_le_of_lt hri)]
        show cond (Nat.beq (i + 1) r) _ (cond (Nat.beq (i + 1) (r + 1)) _ _) = _
        rw [beq_ne (fun e' => Nat.lt_irrefl r (Nat.lt_trans hri (by rw [← e']; exact Nat.lt_succ_self i))),
          beq_ne (fun e' => e (Nat.succ.inj e'))]; rfl

def tp (A : Nat → Nat → R) : Nat → Nat → R := fun i j => A j i

theorem det_tp (n : Nat) (A : Nat → Nat → R) : det K n (tp A) = det K n A := LibDetTrans.det_trans K n A

def moveC (c : Nat) (A : Nat → Nat → R) : Nat → Nat → R := tp (moveR c (tp A))

theorem det_moveC (n c : Nat) (A : Nat → Nat → R) (h : c < n) : det K n (moveC c A) = K.mul (sg K c) (det K n A) := by
  show det K n (tp _) = _
  rw [det_tp, det_moveR K n c _ h, det_tp]

def sk (x i : Nat) : Nat := cond (Nat.blt i x) i (i + 1)

def del (r c : Nat) (A : Nat → Nat → R) : Nat → Nat → R := fun i j => A (sk r i) (sk c j)

/-- **Unit row:** row r = e_c ⇒ det A = (−1)^{r+c} det (del r c A). -/
theorem det_unit_row (n r c : Nat) (hr : r < n + 1) (hc : c < n + 1) (A : Nat → Nat → R)
    (h1 : A r c = K.one) (h0 : ∀ j, j ≠ c → A r j = K.zero) :
    det K (n + 1) A = K.mul (K.mul (sg K r) (sg K c)) (det K n (del r c A)) := by
  let B := moveC c (moveR r A)
  have hB : det K (n + 1) B = K.mul (sg K c) (K.mul (sg K r) (det K (n + 1) A)) := by
    show det K (n + 1) (moveC c (moveR r A)) = _
    rw [det_moveC K (n + 1) c _ hc, det_moveR K (n + 1) r A hr]
  have hrow : ∀ j, 0 < j → j < n + 1 → B 0 j = K.zero := by
    intro j hj _
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by cases j with | zero => exact absurd hj (Nat.lt_irrefl 0) | succ j => rfl⟩
    show moveR c (tp (moveR r A)) (j' + 1) 0 = _
    rw [moveR_succ]
    show cond (Nat.blt j' c) (moveR r A 0 j') (moveR r A 0 (j' + 1)) = _
    rw [moveR_zero, moveR_zero]
    cases Nat.lt_or_ge j' c with
    | inl h => rw [blt_true h]; exact h0 j' (Nat.ne_of_lt h)
    | inr h => rw [blt_false h]; exact h0 (j' + 1) (fun e => Nat.not_succ_le_self j' (by have h' := h; rw [← e] at h'; exact h'))
  have h00 : B 0 0 = K.one := by
    show moveR c (tp (moveR r A)) 0 0 = _
    rw [moveR_zero]; show moveR r A 0 c = _; rw [moveR_zero]; exact h1
  have e := det_row0_single K n B hrow
  rw [h00] at e
  have hm : det K n (minor B 0) = det K n (del r c A) := by
    apply det_ext; intro i j _ _
    show moveR c (tp (moveR r A)) (cond (Nat.blt j 0) j (j + 1)) (i + 1) = A (sk r i) (sk c j)
    rw [blt_false (Nat.zero_le j)]
    show moveR c (tp (moveR r A)) (j + 1) (i + 1) = _
    rw [moveR_succ]
    show cond (Nat.blt j c) (moveR r A (i + 1) j) (moveR r A (i + 1) (j + 1)) = _
    rw [moveR_succ, moveR_succ]
    unfold sk
    cases Nat.lt_or_ge j c with
    | inl h =>
      rw [blt_true h]
      cases Nat.lt_or_ge i r with
      | inl h' => rw [blt_true h']; rfl
      | inr h' => rw [blt_false h']; rfl
    | inr h =>
      rw [blt_false h]
      cases Nat.lt_or_ge i r with
      | inl h' => rw [blt_true h']; rfl
      | inr h' => rw [blt_false h']; rfl
  rw [hm] at e
  have sq : ∀ m, K.mul (sg K m) (sg K m) = K.one := fun m => by
    induction m with
    | zero => show K.mul K.one K.one = K.one; lib_ring
    | succ m ih =>
      show K.mul (K.mul (sg K m) (K.neg K.one)) (K.mul (sg K m) (K.neg K.one)) = K.one
      have e2 : K.mul (K.mul (sg K m) (K.neg K.one)) (K.mul (sg K m) (K.neg K.one)) = K.mul (sg K m) (sg K m) := by
        generalize sg K m = a; lib_ring
      rw [e2, ih]
  have : det K (n + 1) A = K.mul (K.mul (sg K r) (sg K c)) (det K (n + 1) B) := by
    rw [hB]
    have h2 : K.mul (K.mul (sg K r) (sg K c)) (K.mul (sg K c) (K.mul (sg K r) (det K (n + 1) A)))
        = K.mul (K.mul (K.mul (sg K r) (sg K r)) (K.mul (sg K c) (sg K c))) (det K (n + 1) A) := by
      generalize sg K r = a; generalize sg K c = b; generalize det K (n + 1) A = d; lib_ring
    rw [h2, sq, sq]; generalize det K (n + 1) A = d; lib_ring
  rw [this, e]; generalize det K n (del r c A) = d; generalize sg K r = a; generalize sg K c = b; lib_ring

end LibUnitRow

#print axioms LibUnitRow.det_moveR
#print axioms LibUnitRow.moveR_succ
#print axioms LibUnitRow.det_unit_row

#print axioms LibUnitRow.beq_ne
#print axioms LibUnitRow.moveR_zero
#print axioms LibUnitRow.det_tp
#print axioms LibUnitRow.det_moveC
