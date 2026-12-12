/-
  lang/NormSmall — T51 / G4 (b1) at all n, tool for (sw2b, primitivity of minimal vectors): **no element of
  O = ℤ[(1 + √−11)/2] has norm 2; hence every element has norm 0, 1 or ≥ 3** (4 · 2 = 8 = A² + 11 B² has no solution).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.Euc11

namespace NormSmall

open Euc11 (en nrm)

theorem lt_ne {a b : Nat} (h : a = b) (hl : a + 1 ≤ b) : False :=
  Nat.not_succ_le_self a (Nat.le_trans hl (Nat.le_of_eq h.symm))

/-- 8 = A² + 11 B² is impossible. -/
theorem no8 (A B : Nat) (h : 4 * 2 = A * A + 11 * (B * B)) : False := by
  match B, h with
  | 0, h =>
    match A, h with
    | 0, h => exact lt_ne h.symm (Nat.le.intro (k := 7) rfl)
    | 1, h => exact lt_ne h.symm (Nat.le.intro (k := 6) rfl)
    | 2, h => exact lt_ne h.symm (Nat.le.intro (k := 3) rfl)
    | A + 3, h =>
      have e : (A + 3) * (A + 3) + 11 * (0 * 0) = (A * A + 6 * A) + 9 := by lib_nat
      rw [e] at h
      exact lt_ne h (Nat.le_add_left 9 _)
  | B + 1, h =>
    have e : A * A + 11 * ((B + 1) * (B + 1)) = (A * A + 11 * (B * B) + 22 * B + 2) + 9 := by lib_nat
    rw [e] at h
    exact lt_ne h (Nat.le_add_left 9 _)

/-- **N z ≠ 2.** -/
theorem no_two (z : Int × Int) (h : nrm z = 2) : False := by
  have f := Euc11.four_nrm z
  rw [h] at f
  exact no8 _ _ f

/-- **N z ∈ {0, 1} or N z ≥ 3.** -/
theorem small (z : Int × Int) : nrm z = 0 ∨ nrm z = 1 ∨ 3 ≤ nrm z := by
  match hz : nrm z with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact (no_two z hz).elim
  | m + 3 => exact Or.inr (Or.inr (Nat.le_add_left 3 m))

end NormSmall

#print axioms NormSmall.lt_ne
#print axioms NormSmall.no8
#print axioms NormSmall.no_two
#print axioms NormSmall.small
