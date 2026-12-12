/-
  lang/PhiSize — T43, cycle 486: size bounds for the squarefree induction (step I4).

    gN_le        gN(y, m) ≤ y^m                       (y ≥ 2)
    gN_bounds    y^m ≤ gN(y, m + 1) ≤ 2·y^m            (y ≥ 2)
    size_step    Y·Z ≤ c·F₁, F₁ ≤ c·Y·Z, Y ≤ c·F₀, F₀ ≤ c·Y, F₁ = F₀·F, Y ≥ 1  ⇒  Z ≤ c²·F and F ≤ c²·Z
    two_le       Z ≤ C·F, C < Z ⇒ 2 ≤ F
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.TwoPrime

namespace PhiSize

open TwoPrime

theorem gN_le (y' : Nat) : ∀ m, gN (y' + 1 + 1) m ≤ (y' + 1 + 1) ^ m
  | 0 => Nat.zero_le 1
  | m + 1 => by
    show gN (y' + 1 + 1) m + (y' + 1 + 1) ^ m ≤ (y' + 1 + 1) ^ m * (y' + 1 + 1)
    have h := Nat.add_le_add_right (gN_le y' m) ((y' + 1 + 1) ^ m)
    refine Nat.le_trans h ?_
    have e : (y' + 1 + 1) ^ m * (y' + 1 + 1) = ((y' + 1 + 1) ^ m + (y' + 1 + 1) ^ m) + (y' + 1 + 1) ^ m * y' := by
      generalize (y' + 1 + 1) ^ m = P; lib_nat
    rw [e]; exact Nat.le_add_right _ _

theorem gN_bounds (y' m : Nat) :
    (y' + 1 + 1) ^ m ≤ gN (y' + 1 + 1) (m + 1) ∧ gN (y' + 1 + 1) (m + 1) ≤ 2 * (y' + 1 + 1) ^ m := by
  refine ⟨Nat.le_add_left _ _, ?_⟩
  show gN (y' + 1 + 1) m + (y' + 1 + 1) ^ m ≤ _
  have h := Nat.add_le_add_right (gN_le y' m) ((y' + 1 + 1) ^ m)
  exact Nat.le_trans h (Nat.le_of_eq (by generalize (y' + 1 + 1) ^ m = P; lib_nat))

theorem size_step (c Y Z F0 F1 F : Nat) (hY : 1 ≤ Y) (l1 : Y * Z ≤ c * F1) (u1 : F1 ≤ c * (Y * Z))
    (l0 : Y ≤ c * F0) (u0 : F0 ≤ c * Y) (hF : F1 = F0 * F) : Z ≤ c * c * F ∧ F ≤ c * c * Z := by
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := Y) _ hY
    calc Y * Z ≤ c * F1 := l1
      _ = c * F0 * F := by rw [hF]; lib_nat
      _ ≤ c * (c * Y) * F := Nat.mul_le_mul_right F (Nat.mul_le_mul_left c u0)
      _ = Y * (c * c * F) := by lib_nat
  · apply Nat.le_of_mul_le_mul_left (c := Y) _ hY
    calc Y * F ≤ c * F0 * F := Nat.mul_le_mul_right F l0
      _ = c * F1 := by rw [hF]; lib_nat
      _ ≤ c * (c * (Y * Z)) := Nat.mul_le_mul_left c u1
      _ = Y * (c * c * Z) := by lib_nat

theorem two_le (C Z F : Nat) (h : Z ≤ C * F) (hC : C < Z) : 2 ≤ F := by
  match F, h with
  | 0, h => exact absurd (Nat.lt_of_lt_of_le hC (Nat.le_trans h (Nat.le_of_eq (Nat.mul_zero C)))) (Nat.not_lt_zero C)
  | 1, h => exact absurd (Nat.lt_of_lt_of_le hC (Nat.le_trans h (Nat.le_of_eq (Nat.mul_one C)))) (Nat.lt_irrefl C)
  | F + 2, _ => exact Nat.le_add_left 2 F

end PhiSize

#print axioms PhiSize.gN_le
#print axioms PhiSize.gN_bounds
#print axioms PhiSize.size_step
#print axioms PhiSize.two_le
