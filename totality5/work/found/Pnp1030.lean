/-
  T330 piece 1030. found/Pnp1030 -- the ones of a binary counter are logarithmic in its value
  (route (a)-2, route R1, the time count (viii): the cost of the record read and of each INC grows
  with the ones of the log position register, whose value is t (w + 2); distinct powers of two in
  a sum give pow2 (ones l) <= binV l + 1, so the ones stay below any J with t (w + 2) < pow2 J,
  whatever the length of the register).

  ones_pow2: pow2 (ones l) <= binV l + 1. pow2_le_inv: pow2 a <= pow2 b gives a <= b. ones_le:
  binV l < pow2 J gives ones l <= J.
    * e11, e12, ones_pow2, pow2_le_inv, ones_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1029
import found.Pnp992

namespace Found.Pnp1030

open Found.Pnp9 (pow2)
open Found.Pnp774 (binV)
open Found.Pnp819 (ones)

theorem e11 (b : Nat) : b + 1 <= 2 * b + 1 := by
  have e : 2 * b + 1 = b + b + 1 := by lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.le_add_right b b) 1

theorem e12 (b : Nat) : (b + 1) + (b + 1) = 2 * b + 1 + 1 := by lib_nat

theorem ones_pow2 : forall l : List Bool, pow2 (ones l) <= binV l + 1
  | [] => Nat.le_refl 1
  | false :: t => Nat.le_trans (ones_pow2 t) (e11 (binV t))
  | true :: t => by
    show pow2 (ones t) + pow2 (ones t) <= 2 * binV t + 1 + 1
    rw [← e12]
    exact Nat.add_le_add (ones_pow2 t) (ones_pow2 t)

theorem pow2_le_inv (a b : Nat) (h : pow2 a <= pow2 b) : a <= b := by
  cases Nat.lt_or_ge b a with
  | inr ge => exact ge
  | inl lt =>
    have h1 : pow2 (b + 1) <= pow2 a := Found.Pnp208.pow2_mono (b + 1) a lt
    have h2 : pow2 b < pow2 (b + 1) := by
      show pow2 b < pow2 b + pow2 b
      exact Nat.lt_add_of_pos_right (Found.Pnp992.pow2_pos b)
    exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 h)) (Nat.lt_irrefl _)

theorem ones_le (l : List Bool) (J : Nat) (h : binV l < pow2 J) : ones l <= J :=
  pow2_le_inv _ _ (Nat.le_trans (ones_pow2 l) h)

end Found.Pnp1030

#print axioms Found.Pnp1030.e11
#print axioms Found.Pnp1030.e12
#print axioms Found.Pnp1030.ones_pow2
#print axioms Found.Pnp1030.pow2_le_inv
#print axioms Found.Pnp1030.ones_le
