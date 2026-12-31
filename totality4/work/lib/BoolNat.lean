/-
  lib/BoolNat.lean — T46 shared library, cycle 135: Bool decisions and natural-number propositions (axiom-free version).

  Lemmas recurring in computational certificates (check by Bool → theorem):
    beq_eq, beq_ne, eq_beq, ne_beq         both directions of Nat.beq a b = true ↔ a = b, and the false side
    ble_le, ble_gt, le_ble, gt_ble         Nat.ble a b = true ↔ a ≤ b, false ↔ b < a
    blt_lt, blt_ge                         Nat.blt
    cond_t, cond_f                         reducing cond true/false (for rw)
    bool_cases                             b = true ∨ b = false
  (Core's Nat.beq_eq, Nat.ble_eq, Bool.and_eq_true … are iffs, so rewriting with them pulls in propext.)
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibBoolNat

theorem beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem eq_beq (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ n ih => exact ih

theorem beq_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := fun e => by
  rw [e, eq_beq] at h; exact Bool.noConfusion h

theorem ne_beq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (beq_eq hb) h

theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem le_ble {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_gt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.lt_or_ge b a with
  | inl hl => exact hl
  | inr hg => rw [le_ble hg] at h; exact Bool.noConfusion h

theorem gt_ble {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.lt_of_lt_of_le h (ble_le hb)) (Nat.lt_irrefl _)

theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := ble_le h
theorem blt_ge {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := Nat.le_of_lt_succ (ble_gt h)

theorem cond_t {α : Type} (x y : α) : cond true x y = x := rfl
theorem cond_f {α : Type} (x y : α) : cond false x y = y := rfl

theorem bool_cases (b : Bool) : b = true ∨ b = false := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

end LibBoolNat

#print axioms LibBoolNat.beq_eq
#print axioms LibBoolNat.ne_beq
#print axioms LibBoolNat.ble_gt
#print axioms LibBoolNat.gt_ble
#print axioms LibBoolNat.blt_ge

#print axioms LibBoolNat.eq_beq
#print axioms LibBoolNat.beq_ne
#print axioms LibBoolNat.ble_le
#print axioms LibBoolNat.le_ble
#print axioms LibBoolNat.blt_lt
#print axioms LibBoolNat.cond_t
#print axioms LibBoolNat.cond_f
#print axioms LibBoolNat.bool_cases
