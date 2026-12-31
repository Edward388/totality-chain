/-
  T194 (classifying topos), part 25. found/Gt25 — a diagonal enumeration
  of ℕ × ℕ (onto), used to combine countably many countable families.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt24

namespace Found

namespace Gt

def dg : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 => match dg k with
    | (a, 0) => (0, a + 1)
    | (a, b + 1) => (a + 1, b)

theorem dg_succ_zero {k a : Nat} (h : dg k = (a, 0)) : dg (k + 1) = (0, a + 1) := by
  show (match dg k with
    | (a, 0) => (0, a + 1)
    | (a, b + 1) => (a + 1, b)) = (0, a + 1)
  rw [h]

theorem dg_succ_succ {k a b : Nat} (h : dg k = (a, b + 1)) : dg (k + 1) = (a + 1, b) := by
  show (match dg k with
    | (a, 0) => (0, a + 1)
    | (a, b + 1) => (a + 1, b)) = (a + 1, b)
  rw [h]

theorem dg_onto_aux : (s : Nat) → ∀ a b, a + b = s → ∃ k, dg k = (a, b)
  | 0, a, b, h => match a, b, h with
    | 0, 0, _ => ⟨0, rfl⟩
    | _ + 1, _, h => (Nat.noConfusion (h.symm.trans (Nat.succ_add _ _)).symm)
    | 0, _ + 1, h => Nat.noConfusion h
  | s + 1, a, b, h => by
    induction a generalizing b with
    | zero =>
      match b with
      | 0 => exact Nat.noConfusion h
      | b' + 1 =>
        have hb : b' = s := Nat.succ.inj (by rw [Nat.zero_add] at h; exact h)
        match dg_onto_aux s b' 0 (by rw [Nat.add_zero]; exact hb) with
        | ⟨k, hk⟩ => exact ⟨k + 1, dg_succ_zero hk⟩
    | succ a ih =>
      match ih (b + 1) (by rw [Nat.add_succ, ← Nat.succ_add]; exact h) with
      | ⟨k, hk⟩ => exact ⟨k + 1, dg_succ_succ hk⟩

theorem dg_onto (a b : Nat) : ∃ k, dg k = (a, b) := dg_onto_aux (a + b) a b rfl

end Gt

end Found

#print axioms Found.Gt.dg_onto
#print axioms Found.Gt.dg_succ_zero
#print axioms Found.Gt.dg_succ_succ
#print axioms Found.Gt.dg_onto_aux
