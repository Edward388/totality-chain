/-
  lib/TwoRow.lean — T46 shared library, cycle 616 (G374a): sign of row swaps and the row structure of the shifted identity matrix.

  Any commutative ring:
    sr_i, sr_o        setRow entries
    swap_rows         det(A with row i x, row r y) = −det(A with row i y, row r x)   (i ≠ r, any row positions)
    cr i r            the column such that row r (r ≠ i) of the shifted identity Z_i = minor I (i+1) is e_{cr}: r + 1 if r < i, r if r > i
    rowZ              r ≠ i ⇒ Z_i r c = I (cr i r) c
  Lean 4 core only, no axioms.
-/
import lib.CharThree

namespace LibTwoRow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibCharLin

variable {R : Type} (K : CRing R)

theorem sr_i (A : Nat → Nat → R) (k : Nat) (v : Nat → R) (j : Nat) : setRow A k v k j = v j := by
  show cond (Nat.beq k k) (v j) (A k j) = v j; rw [LibDqRows.beq_self]; rfl

theorem sr_o (A : Nat → Nat → R) (k : Nat) (v : Nat → R) (r j : Nat) (h : r ≠ k) : setRow A k v r j = A r j := by
  show cond (Nat.beq r k) (v j) (A r j) = A r j; rw [LibDetAlt.beq_ne h]; rfl

def S2 (A : Nat → Nat → R) (i r : Nat) (x y : Nat → R) : Nat → Nat → R := setRow (setRow A i x) r y

theorem S2_i (A : Nat → Nat → R) (i r : Nat) (x y : Nat → R) (h : i ≠ r) (j : Nat) : S2 A i r x y i j = x j := by
  unfold S2; rw [sr_o _ _ _ _ _ h, sr_i]
theorem S2_r (A : Nat → Nat → R) (i r : Nat) (x y : Nat → R) (j : Nat) : S2 A i r x y r j = y j := by
  unfold S2; rw [sr_i]
theorem S2_o (A : Nat → Nat → R) (i r : Nat) (x y : Nat → R) (ρ j : Nat) (h1 : ρ ≠ i) (h2 : ρ ≠ r) : S2 A i r x y ρ j = A ρ j := by
  unfold S2; rw [sr_o _ _ _ _ _ h2, sr_o _ _ _ _ _ h1]

/-- Addition in row i. -/
theorem add_i (n : Nat) (A : Nat → Nat → R) (i r : Nat) (hi : i < n) (hir : i ≠ r) (x x' y : Nat → R) :
    det K n (S2 A i r (fun j => K.add (x j) (x' j)) y) = K.add (det K n (S2 A i r x y)) (det K n (S2 A i r x' y)) := by
  apply LibDetRow.det_row_add K n _ _ _ i hi
  · intro j; rw [S2_i _ _ _ _ _ hir, S2_i _ _ _ _ _ hir, S2_i _ _ _ _ _ hir]
  · intro ρ j hρ
    cases Nat.decEq ρ r with
    | isTrue e => subst e; rw [S2_r, S2_r]
    | isFalse e => rw [S2_o _ _ _ _ _ _ _ hρ e, S2_o _ _ _ _ _ _ _ hρ e]
  · intro ρ j hρ
    cases Nat.decEq ρ r with
    | isTrue e => subst e; rw [S2_r, S2_r]
    | isFalse e => rw [S2_o _ _ _ _ _ _ _ hρ e, S2_o _ _ _ _ _ _ _ hρ e]

/-- Addition in row r. -/
theorem add_r (n : Nat) (A : Nat → Nat → R) (i r : Nat) (hr : r < n) (hir : i ≠ r) (x y y' : Nat → R) :
    det K n (S2 A i r x (fun j => K.add (y j) (y' j))) = K.add (det K n (S2 A i r x y)) (det K n (S2 A i r x y')) := by
  apply LibDetRow.det_row_add K n _ _ _ r hr
  · intro j; rw [S2_r, S2_r, S2_r]
  · intro ρ j hρ
    cases Nat.decEq ρ i with
    | isTrue e => subst e; rw [S2_i _ _ _ _ _ hir, S2_i _ _ _ _ _ hir]
    | isFalse e => rw [S2_o _ _ _ _ _ _ _ e hρ, S2_o _ _ _ _ _ _ _ e hρ]
  · intro ρ j hρ
    cases Nat.decEq ρ i with
    | isTrue e => subst e; rw [S2_i _ _ _ _ _ hir, S2_i _ _ _ _ _ hir]
    | isFalse e => rw [S2_o _ _ _ _ _ _ _ e hρ, S2_o _ _ _ _ _ _ _ e hρ]

theorem same (n : Nat) (A : Nat → Nat → R) (i r : Nat) (hi : i < n) (hr : r < n) (hir : i ≠ r) (x : Nat → R) :
    det K n (S2 A i r x x) = K.zero :=
  LibDetRowOp.det_eq_rows' K n _ i r hir hi hr (fun j => by rw [S2_i _ _ _ _ _ hir, S2_r])

/-- **Row swap: det(…x…y…) = −det(…y…x…).** -/
theorem swap_rows (n : Nat) (A : Nat → Nat → R) (i r : Nat) (hi : i < n) (hr : r < n) (hir : i ≠ r) (x y : Nat → R) :
    det K n (S2 A i r x y) = K.neg (det K n (S2 A i r y x)) := by
  have h0 := same K n A i r hi hr hir (fun j => K.add (x j) (y j))
  rw [add_i K n A i r hi hir, add_r K n A i r hr hir, add_r K n A i r hr hir,
    same K n A i r hi hr hir x, same K n A i r hi hr hir y] at h0
  generalize det K n (S2 A i r x y) = a at h0 ⊢
  generalize det K n (S2 A i r y x) = b at h0 ⊢
  have e : a = K.add (K.add (K.add K.zero a) (K.add b K.zero)) (K.neg b) := by lib_ring
  rw [e, h0]; lib_ring

def cr (i r : Nat) : Nat := cond (Nat.blt r i) (r + 1) r

theorem bt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem bf {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inl hl => rw [LibDetAlt.blt_true hl] at h; exact Bool.noConfusion h
  | inr hg => exact hg

theorem key (i ρ c : Nat) (h : ρ ≠ i) : (ρ + 1 = cond (Nat.blt c (i + 1)) c (c + 1)) ↔ (cr i ρ = c) := by
  unfold cr
  cases hb : Nat.blt c (i + 1) <;> cases hr : Nat.blt ρ i
  · exact ⟨fun e => Nat.succ.inj e, fun e => by show ρ + 1 = c + 1; rw [show ρ = c from e]⟩
  · have h1 := bf hb; have h2 := bt hr
    exact ⟨fun e => by
        have e' : ρ = c := Nat.succ.inj e
        rw [e'] at h2; exact absurd (Nat.lt_trans h2 (Nat.lt_succ_self i)) (Nat.not_lt_of_le h1),
      fun e => by
        have e' : ρ + 1 = c := e
        rw [← e'] at h1; exact absurd (Nat.le_of_succ_le_succ h1) (Nat.not_le_of_lt h2)⟩
  · have h1 := bt hb; have h2 := bf hr
    have hl : i < ρ := Nat.lt_of_le_of_ne h2 (fun e => h e.symm)
    exact ⟨fun e => by
        have e' : ρ + 1 = c := e
        rw [← e'] at h1; exact absurd (Nat.lt_of_succ_lt_succ h1) (Nat.not_lt_of_le (Nat.le_of_lt hl)),
      fun e => by
        have e' : ρ = c := e
        rw [← e'] at h1; exact absurd (Nat.le_of_lt_succ h1) (Nat.not_le_of_lt hl)⟩
  · exact ⟨fun e => e, fun e => e⟩

theorem rowZ (i ρ c : Nat) (h : ρ ≠ i) : minor (idM K) (i + 1) ρ c = idM K (cr i ρ) c := by
  show indK (toSemi K) (decide (ρ + 1 = cond (Nat.blt c (i + 1)) c (c + 1))) = indK (toSemi K) (decide (cr i ρ = c))
  rw [LibGS.decide_congr (key i ρ c h).1 (key i ρ c h).2]

end LibTwoRow

#print axioms LibTwoRow.swap_rows
#print axioms LibTwoRow.rowZ

#print axioms LibTwoRow.sr_i
#print axioms LibTwoRow.sr_o
#print axioms LibTwoRow.S2_i
#print axioms LibTwoRow.S2_r
#print axioms LibTwoRow.S2_o
#print axioms LibTwoRow.add_i
#print axioms LibTwoRow.add_r
#print axioms LibTwoRow.same
#print axioms LibTwoRow.bt
#print axioms LibTwoRow.bf
#print axioms LibTwoRow.key
