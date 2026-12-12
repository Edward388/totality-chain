/-
  ym/BigK — T45, G44g (integer-parameter realisation, Nat part): exponentials beat the polynomials needed for the
  large-Q cells 1−Q ∈ [1/(4K+1), 1/(4K)]:  30(4K+1)⁴ ≤ 4^K (K ≥ 15),  384 m³ ≤ 16^m (m ≥ 4). Lean 4 core only, no axioms.
  (Core Nat.mul_assoc / Nat.mul_left_comm use propext, so only variable-level lib_nat and closed rfl are used.)
-/
import ym.Bern

namespace BigK

theorem p4_mono {x y : Nat} (h : x ≤ y) : x * x * x * x ≤ y * y * y * y :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) h) h

theorem p3_mono {x y : Nat} (h : x ≤ y) : x * x * x ≤ y * y * y :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem sc4 (c x : Nat) : c * x * (c * x) * (c * x) * (c * x) = c * c * c * c * (x * x * x * x) := by lib_nat
theorem sc3 (c x : Nat) : c * x * (c * x) * (c * x) = c * c * c * (x * x * x) := by lib_nat
theorem massoc (a b c : Nat) : a * (b * c) = a * b * c := by lib_nat
theorem mcomm3 (a b c : Nat) : a * (b * c) = b * (a * c) := by lib_nat

theorem stepA (X Y P : Nat) (r4 : 625 * X ≤ 2401 * Y) (ih : 30 * Y ≤ P) : 30 * X ≤ 4 * P := by
  have s : 625 * X ≤ 625 * (4 * Y) := by
    rw [massoc, show 625 * 4 = 2500 from rfl]
    exact Nat.le_trans r4 (Nat.mul_le_mul_right Y (by decide))
  have x4 : X ≤ 4 * Y := Nat.le_of_mul_le_mul_left s (by decide)
  calc 30 * X ≤ 30 * (4 * Y) := Nat.mul_le_mul_left 30 x4
    _ = 4 * (30 * Y) := mcomm3 _ _ _
    _ ≤ 4 * P := Nat.mul_le_mul_left 4 ih

theorem ratio57 (c : Nat) : 5 * (4 * (c + 3 + 1) + 1) ≤ 7 * (4 * (c + 3) + 1) := Nat.le.intro (k := 8 * c + 6) (by lib_nat)

theorem n1 (b : Nat) : 30 * ((4 * (b + 15) + 1) * (4 * (b + 15) + 1) * (4 * (b + 15) + 1) * (4 * (b + 15) + 1)) ≤ 4 ^ (b + 15) := by
  induction b with
  | zero => exact Nat.le_of_ble_eq_true rfl
  | succ b ih =>
    have r : 5 * (4 * (b + 1 + 15) + 1) ≤ 7 * (4 * (b + 15) + 1) := by
      have := ratio57 (b + 12)
      rw [show b + 12 + 3 + 1 = b + 1 + 15 from rfl, show b + 12 + 3 = b + 15 from rfl] at this; exact this
    have r4 := p4_mono r
    rw [sc4, sc4, show 5 * 5 * 5 * 5 = 625 from rfl, show 7 * 7 * 7 * 7 = 2401 from rfl] at r4
    have := stepA _ _ _ r4 ih
    rw [show b + 1 + 15 = (b + 15) + 1 by lib_nat]
    exact Nat.le_trans this (Nat.le_of_eq (Nat.mul_comm _ _))

theorem stepB (X Y P : Nat) (r3 : X ≤ 2 * 2 * 2 * Y) (ih : 384 * Y ≤ P) : 384 * X ≤ 16 * P := by
  have st : X ≤ 16 * Y := Nat.le_trans r3 (Nat.mul_le_mul_right Y (by decide))
  calc 384 * X ≤ 384 * (16 * Y) := Nat.mul_le_mul_left 384 st
    _ = 16 * (384 * Y) := mcomm3 _ _ _
    _ ≤ 16 * P := Nat.mul_le_mul_left 16 ih

theorem n4 : ∀ a, 384 * ((a + 4) * (a + 4) * (a + 4)) ≤ 16 ^ (a + 4)
  | 0 => by decide
  | a + 1 => by
    have ih := n4 a
    have r : a + 1 + 4 ≤ 2 * (a + 4) := Nat.le.intro (k := a + 3) (by lib_nat)
    have r3 := p3_mono r
    rw [sc3] at r3
    have := stepB _ _ _ r3 ih
    rw [show a + 1 + 4 = (a + 4) + 1 by lib_nat]
    exact Nat.le_trans this (Nat.le_of_eq (Nat.mul_comm _ _))

end BigK

#print axioms BigK.n1
#print axioms BigK.n4
