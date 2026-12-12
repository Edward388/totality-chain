/-
  ns/PolyBound.lean — T37 cycle 949 (goal G624c, piece 7): the polynomial inequality behind the uniform bound
  of Σ_p |k_p|_∞^{−4}. With a ≥ 1, b = a + 1 and D = b³ + b²a + ba² + a³ (so b⁴ = a⁴ + D):
    four_diff   b⁴ = a⁴ + D
    poly_bound  (a + b)³ · D ≤ 108 · a³ · b³
  from a + b ≤ 3a and D ≤ 4b³; i.e. (2a+1)³(a^{−4} − (a+1)^{−4}) ≤ 108 (a^{−1} − (a+1)^{−1}).
  (The sharp constant is 51 — computed — but its witness identity is too heavy for the kernel; 108 suffices.)

  Lean 4 core plus lib/Semi (lib_nat).
-/
import lib.Semi

namespace PolyBound

theorem four_diff (a : Nat) :
    (a + 1) * (a + 1) * (a + 1) * (a + 1) = a * a * a * a +
      ((a + 1) * (a + 1) * (a + 1) + (a + 1) * (a + 1) * a + (a + 1) * a * a + a * a * a) := by
  lib_nat

theorem mul3 {x y : Nat} (h : x ≤ y) : x * x * x ≤ y * y * y :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem poly_bound (a : Nat) (ha : 1 ≤ a) :
    (a + (a + 1)) * (a + (a + 1)) * (a + (a + 1)) *
      ((a + 1) * (a + 1) * (a + 1) + (a + 1) * (a + 1) * a + (a + 1) * a * a + a * a * a)
      ≤ 108 * (a * a * a) * ((a + 1) * (a + 1) * (a + 1)) := by
  have hb : a + 1 ≤ a + a := Nat.add_le_add_left ha a
  have h3 : a + (a + 1) ≤ 3 * a := by
    have : a + (a + 1) ≤ a + (a + a) := Nat.add_le_add_left hb a
    have e : a + (a + a) = 3 * a := by lib_nat
    rw [← e]; exact this
  have hab : a ≤ a + 1 := Nat.le_succ a
  let b := a + 1
  have t1 : (a + 1) * (a + 1) * a ≤ b * b * b := Nat.mul_le_mul_left _ hab
  have t2 : (a + 1) * a * a ≤ b * b * b := Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) hab
  have t3 : a * a * a ≤ b * b * b := mul3 hab
  have hD : (a + 1) * (a + 1) * (a + 1) + (a + 1) * (a + 1) * a + (a + 1) * a * a + a * a * a ≤ 4 * (b * b * b) := by
    have s := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl (b * b * b)) t1) t2) t3
    have e : b * b * b + b * b * b + b * b * b + b * b * b = 4 * (b * b * b) := by lib_nat
    rw [← e]; exact s
  have hC := mul3 h3
  have e2 : 3 * a * (3 * a) * (3 * a) * (4 * (b * b * b)) = 108 * (a * a * a) * (b * b * b) := by lib_nat
  rw [← e2]
  exact Nat.mul_le_mul hC hD

end PolyBound

#print axioms PolyBound.four_diff
#print axioms PolyBound.poly_bound
