/-
  T185 (Fagin: NP = ESO), part 18. found/Fg18 — the regions of the
  encoding: the block offsets increase; every position is in the unary
  block, at a separator, at a bit of some block, or past the end; and these
  regions do not overlap.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg17

namespace Found

namespace Fg

open Gt

variable (n : Nat) (ar : Nat → Nat)

theorem le_split' {a b : Nat} (h : a ≤ b) : ∃ j, b = a + j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => match ih with
    | ⟨j, e⟩ => exact ⟨j + 1, by rw [e]; rfl⟩

theorem offE_ge (i : Nat) : n ≤ offE n ar i := by
  induction i with
  | zero => exact Nat.le_refl n
  | succ i ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _))

theorem offE_succ_le {i j : Nat} (h : i < j) : offE n ar (i + 1) ≤ offE n ar j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _))

theorem bit_lt_next {i r : Nat} (hr : r < n ^ ar i) : offE n ar i + 1 + r < offE n ar (i + 1) :=
  Nat.add_lt_add_left hr _

theorem classify (p : Nat) : (m : Nat) → p < n ∨ (∃ i, i < m ∧ p = offE n ar i) ∨
    (∃ i, i < m ∧ ∃ r, r < n ^ ar i ∧ p = offE n ar i + 1 + r) ∨ offE n ar m ≤ p
  | 0 => match Nat.lt_or_ge p n with
    | .inl h => .inl h
    | .inr h => .inr (.inr (.inr h))
  | m + 1 => match classify p m with
    | .inl h => .inl h
    | .inr (.inl ⟨i, hi, e⟩) => .inr (.inl ⟨i, Nat.lt_succ_of_lt hi, e⟩)
    | .inr (.inr (.inl ⟨i, hi, r, hr, e⟩)) => .inr (.inr (.inl ⟨i, Nat.lt_succ_of_lt hi, r, hr, e⟩))
    | .inr (.inr (.inr h)) => match Nat.decEq p (offE n ar m) with
      | isTrue e => .inr (.inl ⟨m, Nat.lt_succ_self m, e⟩)
      | isFalse ne =>
        have h' : offE n ar m + 1 ≤ p := Nat.lt_of_le_of_ne h (fun e => ne e.symm)
        match le_split' h' with
        | ⟨r, e⟩ => match Nat.lt_or_ge r (n ^ ar m) with
          | .inl hr => .inr (.inr (.inl ⟨m, Nat.lt_succ_self m, r, hr, e⟩))
          | .inr hr => .inr (.inr (.inr (by rw [e]; exact Nat.add_le_add_left hr _)))

theorem offE_lt {i j : Nat} (h : i < j) : offE n ar i < offE n ar j :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) (offE_succ_le n ar h)

theorem offE_mono {i j : Nat} (h : i ≤ j) : offE n ar i ≤ offE n ar j :=
  match Nat.eq_or_lt_of_le h with
  | .inl e => by rw [e]; exact Nat.le_refl _
  | .inr hl => Nat.le_of_lt (offE_lt n ar hl)

theorem offE_inj {i j : Nat} (h : offE n ar i = offE n ar j) : i = j :=
  match Nat.lt_or_ge i j with
  | .inl hl => absurd h (Nat.ne_of_lt (offE_lt n ar hl))
  | .inr hg => match Nat.eq_or_lt_of_le hg with
    | .inl e => e.symm
    | .inr hl => absurd h.symm (Nat.ne_of_lt (offE_lt n ar hl))

theorem sep_ne_bit {i j r : Nat} (hr : r < n ^ ar i) : offE n ar j ≠ offE n ar i + 1 + r := fun e =>
  match Nat.lt_or_ge i j with
  | .inl hl => absurd e (Nat.ne_of_gt (Nat.lt_of_lt_of_le (bit_lt_next n ar hr) (offE_succ_le n ar hl)))
  | .inr hg => absurd e (Nat.ne_of_lt (Nat.lt_of_le_of_lt (offE_mono n ar hg)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))))

theorem bit_inj {i j r r' : Nat} (hr : r < n ^ ar i) (hr' : r' < n ^ ar j)
    (e : offE n ar i + 1 + r = offE n ar j + 1 + r') : i = j ∧ r = r' := by
  have hij : i = j := match Nat.lt_or_ge i j with
    | .inl hl => absurd e (Nat.ne_of_lt (Nat.lt_of_lt_of_le (bit_lt_next n ar hr)
        (Nat.le_trans (offE_succ_le n ar hl) (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)))))
    | .inr hg => match Nat.eq_or_lt_of_le hg with
      | .inl e' => e'.symm
      | .inr hl => absurd e.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (bit_lt_next n ar hr')
          (Nat.le_trans (offE_succ_le n ar hl) (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)))))
  subst hij
  exact ⟨rfl, addLeftCancel _ e⟩

theorem region_lt_end {m i : Nat} (hi : i < m) : offE n ar (i + 1) ≤ offE n ar m := offE_mono n ar hi

end Fg

end Found

#print axioms Found.Fg.classify
#print axioms Found.Fg.offE_inj
#print axioms Found.Fg.sep_ne_bit
#print axioms Found.Fg.bit_inj
#print axioms Found.Fg.region_lt_end
#print axioms Found.Fg.le_split'
#print axioms Found.Fg.offE_ge
#print axioms Found.Fg.offE_succ_le
#print axioms Found.Fg.bit_lt_next
#print axioms Found.Fg.offE_lt
#print axioms Found.Fg.offE_mono
