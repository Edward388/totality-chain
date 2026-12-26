/-
  T330 piece 2870. found/Pnp2870 -- cell 3, path (F1) of C2b: the amortized cost of the binary counter.
  With ones l the number of ones in l, one increment satisfies ones (incB l) + aK l = ones l + 1 (pot_step), so over
  N increments from the empty counter the leading-one counts add up to N minus the final ones (pot_sum): the total
  number of steps of N runs of incP (6 aK + 3 each, Pnp2869.inc_run) is at most 9 N (cost_le).
    * ones, cnt, ksum, pot_step, pot_sum, ksum_le, cost, cost_eq, cost_le.
  CIC dependence: none.
-/
import found.Pnp2869
import lib.Semi
namespace Found.Pnp2870
set_option autoImplicit false
open Found.Pnp2869 (incB aK)

def ones : List Bool -> Nat
  | [] => 0
  | false :: l => ones l
  | true :: l => ones l + 1

/-- The counter after N increments from the empty list. -/
def cnt : Nat -> List Bool
  | 0 => []
  | N + 1 => incB (cnt N)

/-- Sum of the leading-one counts of the first N increments. -/
def ksum : Nat -> Nat
  | 0 => 0
  | N + 1 => ksum N + aK (cnt N)

theorem pot_step : forall l : List Bool, ones (incB l) + aK l = ones l + 1
  | [] => rfl
  | false :: l => (Nat.add_zero _).trans rfl
  | true :: l => by
    show ones (incB l) + (aK l + 1) = (ones l + 1) + 1
    rw [← Nat.add_assoc, pot_step l]

/-- **Potential sum: ksum N + ones (cnt N) = N.** -/
theorem pot_sum : forall N : Nat, ksum N + ones (cnt N) = N
  | 0 => rfl
  | N + 1 => by
    show (ksum N + aK (cnt N)) + ones (incB (cnt N)) = N + 1
    rw [Nat.add_assoc, Nat.add_comm (aK (cnt N)), pot_step, ← Nat.add_assoc, pot_sum N]

theorem ksum_le (N : Nat) : ksum N <= N := by
  have e := pot_sum N
  exact Nat.le.intro e

/-- Total steps of N increments. -/
def cost : Nat -> Nat
  | 0 => 0
  | N + 1 => cost N + ((3 * aK (cnt N) + 2) + (3 * aK (cnt N) + 1))

theorem cost_eq : forall N : Nat, cost N = 6 * ksum N + 3 * N
  | 0 => rfl
  | N + 1 => by
    show cost N + ((3 * aK (cnt N) + 2) + (3 * aK (cnt N) + 1)) = 6 * (ksum N + aK (cnt N)) + 3 * (N + 1)
    rw [cost_eq N]
    generalize ksum N = s
    generalize aK (cnt N) = a
    lib_nat

/-- **N increments take at most 9 N steps.** -/
theorem cost_le (N : Nat) : cost N <= 9 * N := by
  rw [cost_eq]
  have h := Nat.mul_le_mul_left 6 (ksum_le N)
  have e : 6 * N + 3 * N = 9 * N := by
    generalize N = n
    lib_nat
  rw [← e]; exact Nat.add_le_add_right h (3 * N)

end Found.Pnp2870

#print axioms Found.Pnp2870.pot_step
#print axioms Found.Pnp2870.pot_sum
#print axioms Found.Pnp2870.ksum_le
#print axioms Found.Pnp2870.cost_eq
#print axioms Found.Pnp2870.cost_le
