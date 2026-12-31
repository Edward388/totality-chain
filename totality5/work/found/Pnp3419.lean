/-
  T330 piece 3419. found/Pnp3419 -- H67 route (i), near-linear decider, step (c4g-14a): the step bound of a counted loop.
  If every pass of the body of the counted loop of Pnp3410 takes at most B steps, k passes take at most
  k (B + 2) + 1 steps (totC_le); the bound of a pass may also be given only for the passes j, ..., j + k - 1 that
  are run (totC_leR). So polylog many phases of a near-linear phase stay near-linear.
    * totC_id, totC_leR, totC_le.
  CIC dependence: none.
-/
import found.Pnp3410
import lib.Semi
namespace Found.Pnp3419
set_option autoImplicit false
open Found.Pnp3410 (totC)

theorem totC_id (k B : Nat) : 1 + B + (1 + (k * (B + 2) + 1)) = (k + 1) * (B + 2) + 1 := by
  lib_nat

/-- **the step bound of a counted loop**, with the pass bound on the passes that are run. -/
theorem totC_leR (c : Nat -> Nat) (B : Nat) : forall k j : Nat, (forall i, i < k -> c (j + i) <= B) ->
    totC c j k <= k * (B + 2) + 1
  | 0, _, _ => Nat.le_of_eq (congrArg (fun a : Nat => a + 1) (Nat.zero_mul (B + 2))).symm
  | k + 1, j, h => by
    have h0 : c j <= B := h 0 (Nat.succ_pos k)
    have ih : totC c (j + 1) k <= k * (B + 2) + 1 := totC_leR c B k (j + 1) (fun i hi =>
      Nat.le_trans (Nat.le_of_eq (congrArg c ((Nat.add_assoc j 1 i).trans (congrArg (Nat.add j) (Nat.add_comm 1 i)))))
        (h (i + 1) (Nat.succ_lt_succ hi)))
    show 1 + c j + (1 + totC c (j + 1) k) <= (k + 1) * (B + 2) + 1
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left h0 1) (Nat.add_le_add_left ih 1)) (Nat.le_of_eq (totC_id k B))

/-- the same with a bound on every pass. -/
theorem totC_le (c : Nat -> Nat) (B : Nat) (h : forall i, c i <= B) (k j : Nat) : totC c j k <= k * (B + 2) + 1 :=
  totC_leR c B k j (fun i _ => h (j + i))

end Found.Pnp3419

#print axioms Found.Pnp3419.totC_id
#print axioms Found.Pnp3419.totC_leR
#print axioms Found.Pnp3419.totC_le
