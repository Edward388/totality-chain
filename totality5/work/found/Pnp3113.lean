/-
  T330 piece 3113. found/Pnp3113 -- H67 route (i), MagU piece MU3c-27c: the decider's counter compares like the count.
  The counter of Pnp2685 is pow2 (count) * pow2 c. Multiplying by the positive pow2 c and taking pow2 keeps every
  comparison: Nat.ble (pow2 a * pow2 c) (pow2 b * pow2 c) = Nat.ble a b (ble_pow, from pow2_le of Pnp2646 one way
  and pow2 b * K < pow2 (b + 1) * K <= pow2 a * K the other way). So by amin_ble of Pnp3112 the choice by the counter
  is the choice by the count (amin_pow).
    * pow2_pos1, mul_lt_dbl, ble_pow, amin_pow.
  CIC dependence: none.
-/
import found.Pnp3112
namespace Found.Pnp3113
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp2636 (amin)
open Found.Pnp2646 (pow2_le)
open Found.Pnp3112 (amin_ble)

theorem pow2_pos1 : forall n, 0 < pow2 n
  | 0 => Nat.succ_pos 0
  | n + 1 => by
    show 0 < pow2 n + pow2 n
    exact Nat.lt_of_lt_of_le (pow2_pos1 n) (Nat.le_add_right _ _)

theorem mul_lt_dbl (x K : Nat) (hx : 0 < x) (hK : 0 < K) : x * K < (x + x) * K := by
  have e : (x + x) * K = x * K + x * K := by lib_nat
  rw [e]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hx hK)

/-- **the counter compares like the count.** -/
theorem ble_pow (a b c : Nat) : Nat.ble (pow2 a * pow2 c) (pow2 b * pow2 c) = Nat.ble a b := by
  cases Found.Pnp2559.lt_or_ge' b a with
  | inl hl =>
    have h1 : pow2 b * pow2 c < pow2 a * pow2 c :=
      Nat.lt_of_lt_of_le (mul_lt_dbl (pow2 b) (pow2 c) (pow2_pos1 b) (pow2_pos1 c))
        (Nat.mul_le_mul_right (pow2 c) (pow2_le (b + 1) a hl))
    have e1 : Nat.ble a b = false := by
      cases e : Nat.ble a b with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le hl (Nat.le_of_ble_eq_true e)) (Nat.lt_irrefl _)
    rw [e1]
    cases e : Nat.ble (pow2 a * pow2 c) (pow2 b * pow2 c) with
    | false => rfl
    | true => exact absurd (Nat.lt_of_lt_of_le h1 (Nat.le_of_ble_eq_true e)) (Nat.lt_irrefl _)
  | inr hg =>
    rw [Nat.ble_eq_true_of_le hg, Nat.ble_eq_true_of_le (Nat.mul_le_mul_right (pow2 c) (pow2_le a b hg))]

/-- **the choice by the counter is the choice by the count.** -/
theorem amin_pow {X : Type} (A : X -> Nat) (c : Nat) (d : X) (l : List X) :
    amin (fun x => pow2 (A x) * pow2 c) d l = amin A d l :=
  amin_ble _ _ (fun x y => ble_pow (A x) (A y) c) d l

end Found.Pnp3113

#print axioms Found.Pnp3113.pow2_pos1
#print axioms Found.Pnp3113.mul_lt_dbl
#print axioms Found.Pnp3113.ble_pow
#print axioms Found.Pnp3113.amin_pow
