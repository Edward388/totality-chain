/-
  hodge/FermatPrimes2.lean — T41 cycle 10: the linear part of Ran's theorem at the character level for
  the primes 17 ≤ m ≤ 47, every dimension (FermatFull.pair_one with certificates found by exact
  elimination, checked by rfl). Together with FermatFull: every prime m ≤ 47.
-/
import hodge.FermatFull

namespace FermatPrimes2
open FTAChain FrobChain FermatPrime FermatFull

set_option maxHeartbeats 0 in
theorem certF17_0 : certF 17 0 34 [0, -1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF17_1 : certF 17 1 34 [-1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF17_2 : certF 17 2 34 [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF17_3 : certF 17 3 34 [0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF17_4 : certF 17 4 34 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF17_5 : certF 17 5 34 [0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF17_6 : certF 17 6 34 [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF17_7 : certF 17 7 34 [0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_17^n, every n: a Hodge character is paired. -/
theorem paired_char_17 (a : List Nat) (hin : AllIn 16 a) (h : HodgeList 17 a) :
    cnt 1 a = cnt 16 a ∧ cnt 2 a = cnt 15 a ∧ cnt 3 a = cnt 14 a ∧ cnt 4 a = cnt 13 a ∧ cnt 5 a = cnt 12 a ∧ cnt 6 a = cnt 11 a ∧ cnt 7 a = cnt 10 a ∧ cnt 8 a = cnt 9 a :=
  ⟨pair_one 17 0 34 [0, -1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF17_0 a hin h,
   pair_one 17 1 34 [-1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF17_1 a hin h,
   pair_one 17 2 34 [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF17_2 a hin h,
   pair_one 17 3 34 [0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF17_3 a hin h,
   pair_one 17 4 34 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF17_4 a hin h,
   pair_one 17 5 34 [0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF17_5 a hin h,
   pair_one 17 6 34 [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF17_6 a hin h,
   pair_one 17 7 34 [0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF17_7 a hin h⟩

set_option maxHeartbeats 0 in
theorem certF19_0 : certF 19 0 38 [0, 0, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF19_1 : certF 19 1 38 [0, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF19_2 : certF 19 2 38 [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF19_3 : certF 19 3 38 [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF19_4 : certF 19 4 38 [-1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF19_5 : certF 19 5 38 [0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF19_6 : certF 19 6 38 [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF19_7 : certF 19 7 38 [0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF19_8 : certF 19 8 38 [0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_19^n, every n: a Hodge character is paired. -/
theorem paired_char_19 (a : List Nat) (hin : AllIn 18 a) (h : HodgeList 19 a) :
    cnt 1 a = cnt 18 a ∧ cnt 2 a = cnt 17 a ∧ cnt 3 a = cnt 16 a ∧ cnt 4 a = cnt 15 a ∧ cnt 5 a = cnt 14 a ∧ cnt 6 a = cnt 13 a ∧ cnt 7 a = cnt 12 a ∧ cnt 8 a = cnt 11 a ∧ cnt 9 a = cnt 10 a :=
  ⟨pair_one 19 0 38 [0, 0, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF19_0 a hin h,
   pair_one 19 1 38 [0, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF19_1 a hin h,
   pair_one 19 2 38 [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF19_2 a hin h,
   pair_one 19 3 38 [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF19_3 a hin h,
   pair_one 19 4 38 [-1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF19_4 a hin h,
   pair_one 19 5 38 [0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF19_5 a hin h,
   pair_one 19 6 38 [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF19_6 a hin h,
   pair_one 19 7 38 [0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF19_7 a hin h,
   pair_one 19 8 38 [0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF19_8 a hin h⟩

set_option maxHeartbeats 0 in
theorem certF23_0 : certF 23 0 138 [-1, -1, -1, -1, -2, -1, -2, -1, -1, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_1 : certF 23 1 138 [-1, -1, -1, -1, 1, 2, 1, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_2 : certF 23 2 138 [-1, -1, -1, 2, 1, 2, 1, -1, -1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_3 : certF 23 3 138 [-1, -1, 2, 2, 1, -1, -2, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_4 : certF 23 4 138 [-2, 1, 1, 1, -1, -2, 2, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_5 : certF 23 5 138 [-1, 2, 2, -1, -2, -1, 1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_6 : certF 23 6 138 [-2, 1, 1, -2, 2, 1, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_7 : certF 23 7 138 [-1, 2, -1, -1, 1, -1, 1, 2, -1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_8 : certF 23 8 138 [-1, 2, -1, -1, 1, -1, 1, -1, 2, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_9 : certF 23 9 138 [1, 1, -2, 1, -1, 1, -1, -2, 1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF23_10 : certF 23 10 138 [-2, 1, 1, 1, -1, 1, -1, 1, -2, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_23^n, every n: a Hodge character is paired. -/
theorem paired_char_23 (a : List Nat) (hin : AllIn 22 a) (h : HodgeList 23 a) :
    cnt 1 a = cnt 22 a ∧ cnt 2 a = cnt 21 a ∧ cnt 3 a = cnt 20 a ∧ cnt 4 a = cnt 19 a ∧ cnt 5 a = cnt 18 a ∧ cnt 6 a = cnt 17 a ∧ cnt 7 a = cnt 16 a ∧ cnt 8 a = cnt 15 a ∧ cnt 9 a = cnt 14 a ∧ cnt 10 a = cnt 13 a ∧ cnt 11 a = cnt 12 a :=
  ⟨pair_one 23 0 138 [-1, -1, -1, -1, -2, -1, -2, -1, -1, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_0 a hin h,
   pair_one 23 1 138 [-1, -1, -1, -1, 1, 2, 1, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_1 a hin h,
   pair_one 23 2 138 [-1, -1, -1, 2, 1, 2, 1, -1, -1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_2 a hin h,
   pair_one 23 3 138 [-1, -1, 2, 2, 1, -1, -2, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_3 a hin h,
   pair_one 23 4 138 [-2, 1, 1, 1, -1, -2, 2, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_4 a hin h,
   pair_one 23 5 138 [-1, 2, 2, -1, -2, -1, 1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_5 a hin h,
   pair_one 23 6 138 [-2, 1, 1, -2, 2, 1, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_6 a hin h,
   pair_one 23 7 138 [-1, 2, -1, -1, 1, -1, 1, 2, -1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_7 a hin h,
   pair_one 23 8 138 [-1, 2, -1, -1, 1, -1, 1, -1, 2, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_8 a hin h,
   pair_one 23 9 138 [1, 1, -2, 1, -1, 1, -1, -2, 1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_9 a hin h,
   pair_one 23 10 138 [-2, 1, 1, 1, -1, 1, -1, 1, -2, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF23_10 a hin h⟩

set_option maxHeartbeats 0 in
theorem certF29_0 : certF 29 0 116 [0, -1, -1, 0, -1, 0, -1, -1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_1 : certF 29 1 116 [-1, 0, 0, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_2 : certF 29 2 116 [-1, 0, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_3 : certF 29 3 116 [0, -1, 0, 1, 1, 1, 0, -1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_4 : certF 29 4 116 [-1, 0, 0, 1, 0, 0, 0, -1, 1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_5 : certF 29 5 116 [0, 0, 1, 1, 0, -1, -1, 0, 0, -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_6 : certF 29 6 116 [-1, 0, 1, 0, 0, -1, 1, 1, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_7 : certF 29 7 116 [-1, 1, 1, -1, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_8 : certF 29 8 116 [-1, 1, 1, -1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_9 : certF 29 9 116 [0, 1, 0, -1, 1, -1, 0, 1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_10 : certF 29 10 116 [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_11 : certF 29 11 116 [0, 1, -1, 0, -1, 0, 1, -1, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_12 : certF 29 12 116 [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF29_13 : certF 29 13 116 [0, 0, -1, 1, 0, 1, -1, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_29^n, every n: a Hodge character is paired. -/
theorem paired_char_29 (a : List Nat) (hin : AllIn 28 a) (h : HodgeList 29 a) :
    cnt 1 a = cnt 28 a ∧ cnt 2 a = cnt 27 a ∧ cnt 3 a = cnt 26 a ∧ cnt 4 a = cnt 25 a ∧ cnt 5 a = cnt 24 a ∧ cnt 6 a = cnt 23 a ∧ cnt 7 a = cnt 22 a ∧ cnt 8 a = cnt 21 a ∧ cnt 9 a = cnt 20 a ∧ cnt 10 a = cnt 19 a ∧ cnt 11 a = cnt 18 a ∧ cnt 12 a = cnt 17 a ∧ cnt 13 a = cnt 16 a ∧ cnt 14 a = cnt 15 a :=
  ⟨pair_one 29 0 116 [0, -1, -1, 0, -1, 0, -1, -1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_0 a hin h,
   pair_one 29 1 116 [-1, 0, 0, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_1 a hin h,
   pair_one 29 2 116 [-1, 0, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_2 a hin h,
   pair_one 29 3 116 [0, -1, 0, 1, 1, 1, 0, -1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_3 a hin h,
   pair_one 29 4 116 [-1, 0, 0, 1, 0, 0, 0, -1, 1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_4 a hin h,
   pair_one 29 5 116 [0, 0, 1, 1, 0, -1, -1, 0, 0, -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_5 a hin h,
   pair_one 29 6 116 [-1, 0, 1, 0, 0, -1, 1, 1, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_6 a hin h,
   pair_one 29 7 116 [-1, 1, 1, -1, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_7 a hin h,
   pair_one 29 8 116 [-1, 1, 1, -1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_8 a hin h,
   pair_one 29 9 116 [0, 1, 0, -1, 1, -1, 0, 1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_9 a hin h,
   pair_one 29 10 116 [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_10 a hin h,
   pair_one 29 11 116 [0, 1, -1, 0, -1, 0, 1, -1, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_11 a hin h,
   pair_one 29 12 116 [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_12 a hin h,
   pair_one 29 13 116 [0, 0, -1, 1, 0, 1, -1, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF29_13 a hin h⟩

set_option maxHeartbeats 0 in
theorem certF31_0 : certF 31 0 558 [-1, -1, -2, -1, -4, -2, -7, -1, -4, -4, -5, -2, -5, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_1 : certF 31 1 558 [-1, -1, -2, -1, -4, -2, 2, -1, 5, 5, 4, 7, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_2 : certF 31 2 558 [-2, -2, -4, -2, 1, 5, 4, 7, 1, 1, -1, -4, -1, -5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_3 : certF 31 3 558 [-1, -1, -2, -1, 5, 7, 2, -1, -4, -4, -5, -2, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_4 : certF 31 4 558 [-4, -4, 1, 5, 2, 1, -1, -4, 2, 2, 7, 1, -2, -1, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_5 : certF 31 5 558 [-2, -2, 5, 7, 1, -4, -5, -2, 1, 1, -1, -4, -1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_6 : certF 31 6 558 [-7, 2, 4, 2, -1, -5, 5, 2, -1, -1, 1, 4, 1, -4, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_7 : certF 31 7 558 [-1, -1, 7, -1, -4, -2, 2, -1, -4, 5, 4, -2, -5, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_8 : certF 31 8 558 [-4, 5, 1, -4, 2, 1, -1, -4, 2, 2, -2, 1, 7, -1, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_9 : certF 31 9 558 [-4, 5, 1, -4, 2, 1, -1, 5, 2, -7, -2, 1, -2, -1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_10 : certF 31 10 558 [-5, 4, -1, -5, 7, -1, 1, 4, -2, -2, 2, -1, 2, 1, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_11 : certF 31 11 558 [-2, 7, -4, -2, 1, -4, 4, -2, 1, 1, -1, 5, -1, -5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_12 : certF 31 12 558 [-5, 4, -1, 4, -2, -1, 1, -5, 7, -2, 2, -1, 2, 1, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_13 : certF 31 13 558 [2, 2, -5, 2, -1, 4, -4, 2, -1, -1, 1, -5, 1, -4, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF31_14 : certF 31 14 558 [1, 1, 2, 1, -5, 2, -2, 1, -5, 4, -4, 2, -4, 7, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_31^n, every n: a Hodge character is paired. -/
theorem paired_char_31 (a : List Nat) (hin : AllIn 30 a) (h : HodgeList 31 a) :
    cnt 1 a = cnt 30 a ∧ cnt 2 a = cnt 29 a ∧ cnt 3 a = cnt 28 a ∧ cnt 4 a = cnt 27 a ∧ cnt 5 a = cnt 26 a ∧ cnt 6 a = cnt 25 a ∧ cnt 7 a = cnt 24 a ∧ cnt 8 a = cnt 23 a ∧ cnt 9 a = cnt 22 a ∧ cnt 10 a = cnt 21 a ∧ cnt 11 a = cnt 20 a ∧ cnt 12 a = cnt 19 a ∧ cnt 13 a = cnt 18 a ∧ cnt 14 a = cnt 17 a ∧ cnt 15 a = cnt 16 a :=
  ⟨pair_one 31 0 558 [-1, -1, -2, -1, -4, -2, -7, -1, -4, -4, -5, -2, -5, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_0 a hin h,
   pair_one 31 1 558 [-1, -1, -2, -1, -4, -2, 2, -1, 5, 5, 4, 7, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_1 a hin h,
   pair_one 31 2 558 [-2, -2, -4, -2, 1, 5, 4, 7, 1, 1, -1, -4, -1, -5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_2 a hin h,
   pair_one 31 3 558 [-1, -1, -2, -1, 5, 7, 2, -1, -4, -4, -5, -2, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_3 a hin h,
   pair_one 31 4 558 [-4, -4, 1, 5, 2, 1, -1, -4, 2, 2, 7, 1, -2, -1, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_4 a hin h,
   pair_one 31 5 558 [-2, -2, 5, 7, 1, -4, -5, -2, 1, 1, -1, -4, -1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_5 a hin h,
   pair_one 31 6 558 [-7, 2, 4, 2, -1, -5, 5, 2, -1, -1, 1, 4, 1, -4, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_6 a hin h,
   pair_one 31 7 558 [-1, -1, 7, -1, -4, -2, 2, -1, -4, 5, 4, -2, -5, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_7 a hin h,
   pair_one 31 8 558 [-4, 5, 1, -4, 2, 1, -1, -4, 2, 2, -2, 1, 7, -1, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_8 a hin h,
   pair_one 31 9 558 [-4, 5, 1, -4, 2, 1, -1, 5, 2, -7, -2, 1, -2, -1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_9 a hin h,
   pair_one 31 10 558 [-5, 4, -1, -5, 7, -1, 1, 4, -2, -2, 2, -1, 2, 1, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_10 a hin h,
   pair_one 31 11 558 [-2, 7, -4, -2, 1, -4, 4, -2, 1, 1, -1, 5, -1, -5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_11 a hin h,
   pair_one 31 12 558 [-5, 4, -1, 4, -2, -1, 1, -5, 7, -2, 2, -1, 2, 1, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_12 a hin h,
   pair_one 31 13 558 [2, 2, -5, 2, -1, 4, -4, 2, -1, -1, 1, -5, 1, -4, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_13 a hin h,
   pair_one 31 14 558 [1, 1, 2, 1, -5, 2, -2, 1, -5, 4, -4, 2, -4, 7, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF31_14 a hin h⟩

set_option maxHeartbeats 0 in
theorem certF37_0 : certF 37 0 2738 [-5, 1, -2, -15, -9, -7, -17, 3, -23, -13, -18, -6, -16, -4, -11, -8, -10, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_1 : certF 37 1 2738 [1, -15, -7, 3, -13, -6, -4, -8, 12, 10, 11, 16, 18, 23, 17, 9, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_2 : certF 37 2 2738 [-2, -7, -23, -6, -11, 12, 8, 16, 13, 17, 15, 5, 1, -9, 3, -18, -4, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_3 : certF 37 3 2738 [-15, 3, -6, -8, 10, 16, 23, 9, 5, -2, -17, -18, -11, -12, 4, 13, 7, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_4 : certF 37 4 2738 [-9, -13, -11, 10, 6, 17, -1, -2, 3, -16, 12, 4, 23, 15, -5, -7, -18, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_5 : certF 37 5 2738 [-7, -6, 12, 16, 17, 5, -9, -18, -10, 4, -3, -1, -15, -13, -8, 11, 23, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_6 : certF 37 6 2738 [-17, -4, 8, 23, -1, -9, -6, -12, 18, 15, -2, -13, -10, 16, 7, -5, 3, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_7 : certF 37 7 2738 [3, -8, 16, 9, -2, -18, -12, 13, -1, -7, -4, 11, 17, -5, -23, -10, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_8 : certF 37 8 2738 [-23, 12, 13, 5, 3, -10, 18, -1, -17, -8, 6, 2, -7, -11, 16, 15, -9, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_9 : certF 37 9 2738 [-13, 10, 17, -2, -16, 4, 15, -7, -8, 18, 5, -23, -12, -3, 1, -6, 11, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_10 : certF 37 10 2738 [-18, 11, 15, -17, 12, -3, -2, -4, 6, 5, -13, 8, 9, -7, -10, 23, 1, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_11 : certF 37 11 2738 [-6, 16, 5, -18, 4, -1, -13, 11, 2, -23, 8, 15, 3, 10, 9, -17, -12, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_12 : certF 37 12 2738 [-16, 18, 1, -11, 23, -15, -10, 17, -7, -12, 9, 3, 8, 2, -13, 4, 5, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_13 : certF 37 13 2738 [-4, 23, -9, -12, 15, -13, 16, -5, -11, -3, -7, 10, 2, -18, 6, 1, -8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_14 : certF 37 14 2738 [-11, 17, 3, 4, -5, -8, 7, -23, 16, 1, -10, 9, -13, 6, -2, 12, 15, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_15 : certF 37 15 2738 [-8, 9, -18, 13, -7, 11, -5, -10, 15, -6, 23, -17, 4, 1, 12, 2, -16, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_16 : certF 37 16 2738 [-10, 2, -4, 7, -18, 23, 3, 6, -9, 11, 1, -12, 5, -8, 15, -16, 17, -13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF37_17 : certF 37 17 2738 [12, 5, -10, -1, -8, 2, -11, 15, -4, 9, -16, 7, -6, 17, -18, -3, -13, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_37^n, every n: a Hodge character is paired. -/
theorem paired_char_37 (a : List Nat) (hin : AllIn 36 a) (h : HodgeList 37 a) :
    cnt 1 a = cnt 36 a ∧ cnt 2 a = cnt 35 a ∧ cnt 3 a = cnt 34 a ∧ cnt 4 a = cnt 33 a ∧ cnt 5 a = cnt 32 a ∧ cnt 6 a = cnt 31 a ∧ cnt 7 a = cnt 30 a ∧ cnt 8 a = cnt 29 a ∧ cnt 9 a = cnt 28 a ∧ cnt 10 a = cnt 27 a ∧ cnt 11 a = cnt 26 a ∧ cnt 12 a = cnt 25 a ∧ cnt 13 a = cnt 24 a ∧ cnt 14 a = cnt 23 a ∧ cnt 15 a = cnt 22 a ∧ cnt 16 a = cnt 21 a ∧ cnt 17 a = cnt 20 a ∧ cnt 18 a = cnt 19 a :=
  ⟨pair_one 37 0 2738 [-5, 1, -2, -15, -9, -7, -17, 3, -23, -13, -18, -6, -16, -4, -11, -8, -10, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_0 a hin h,
   pair_one 37 1 2738 [1, -15, -7, 3, -13, -6, -4, -8, 12, 10, 11, 16, 18, 23, 17, 9, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_1 a hin h,
   pair_one 37 2 2738 [-2, -7, -23, -6, -11, 12, 8, 16, 13, 17, 15, 5, 1, -9, 3, -18, -4, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_2 a hin h,
   pair_one 37 3 2738 [-15, 3, -6, -8, 10, 16, 23, 9, 5, -2, -17, -18, -11, -12, 4, 13, 7, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_3 a hin h,
   pair_one 37 4 2738 [-9, -13, -11, 10, 6, 17, -1, -2, 3, -16, 12, 4, 23, 15, -5, -7, -18, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_4 a hin h,
   pair_one 37 5 2738 [-7, -6, 12, 16, 17, 5, -9, -18, -10, 4, -3, -1, -15, -13, -8, 11, 23, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_5 a hin h,
   pair_one 37 6 2738 [-17, -4, 8, 23, -1, -9, -6, -12, 18, 15, -2, -13, -10, 16, 7, -5, 3, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_6 a hin h,
   pair_one 37 7 2738 [3, -8, 16, 9, -2, -18, -12, 13, -1, -7, -4, 11, 17, -5, -23, -10, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_7 a hin h,
   pair_one 37 8 2738 [-23, 12, 13, 5, 3, -10, 18, -1, -17, -8, 6, 2, -7, -11, 16, 15, -9, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_8 a hin h,
   pair_one 37 9 2738 [-13, 10, 17, -2, -16, 4, 15, -7, -8, 18, 5, -23, -12, -3, 1, -6, 11, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_9 a hin h,
   pair_one 37 10 2738 [-18, 11, 15, -17, 12, -3, -2, -4, 6, 5, -13, 8, 9, -7, -10, 23, 1, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_10 a hin h,
   pair_one 37 11 2738 [-6, 16, 5, -18, 4, -1, -13, 11, 2, -23, 8, 15, 3, 10, 9, -17, -12, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_11 a hin h,
   pair_one 37 12 2738 [-16, 18, 1, -11, 23, -15, -10, 17, -7, -12, 9, 3, 8, 2, -13, 4, 5, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_12 a hin h,
   pair_one 37 13 2738 [-4, 23, -9, -12, 15, -13, 16, -5, -11, -3, -7, 10, 2, -18, 6, 1, -8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_13 a hin h,
   pair_one 37 14 2738 [-11, 17, 3, 4, -5, -8, 7, -23, 16, 1, -10, 9, -13, 6, -2, 12, 15, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_14 a hin h,
   pair_one 37 15 2738 [-8, 9, -18, 13, -7, 11, -5, -10, 15, -6, 23, -17, 4, 1, 12, 2, -16, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_15 a hin h,
   pair_one 37 16 2738 [-10, 2, -4, 7, -18, 23, 3, 6, -9, 11, 1, -12, 5, -8, 15, -16, 17, -13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_16 a hin h,
   pair_one 37 17 2738 [12, 5, -10, -1, -8, 2, -11, 15, -4, 9, -16, 7, -6, 17, -18, -3, -13, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF37_17 a hin h⟩

set_option maxHeartbeats 0 in
theorem certF41_0 : certF 41 0 902 [0, -2, -1, 0, -5, -3, -4, -4, -3, 0, -6, -2, -3, -1, -2, 0, -5, 0, -4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_1 : certF 41 1 902 [-2, 0, -3, -4, 0, -2, -1, 0, 0, 1, 4, 5, 2, 3, 6, 3, 4, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_2 : certF 41 2 902 [-1, -3, -3, -2, -2, 0, -1, 5, 1, 6, 4, 5, 2, 0, 0, -4, 0, -3, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_3 : certF 41 3 902 [0, -4, -2, 0, 1, 5, 3, 3, 5, 0, -1, -4, -6, -2, -4, 0, 1, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_4 : certF 41 4 902 [-5, 0, -2, 1, 0, 6, 3, 0, 0, -3, -1, -4, 5, 2, 4, 2, -1, -4, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_5 : certF 41 5 902 [-3, -2, 0, 5, 6, 5, 0, -4, -3, -4, 0, 0, 0, -2, -4, -1, 1, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_6 : certF 41 6 902 [-4, -1, -1, 3, 3, 0, -4, -2, 4, 2, 5, -2, -3, 0, 0, 6, 0, -1, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_7 : certF 41 7 902 [-4, 0, 5, 3, 0, -4, -2, 0, 0, 2, -3, -1, 4, 6, 1, -5, -3, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_8 : certF 41 8 902 [-3, 0, 1, 5, 0, -3, 4, 0, 0, -4, -5, 2, 3, -1, -2, -1, 6, 2, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_9 : certF 41 9 902 [0, 1, 6, 0, -3, -4, 2, 2, -4, 0, 3, 1, -4, -5, 1, 0, -3, 0, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_10 : certF 41 10 902 [-6, 4, 4, -1, -1, 0, 5, -3, -5, 3, 2, -3, 1, 0, 0, -2, 0, 4, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_11 : certF 41 11 902 [-2, 5, 5, -4, -4, 0, -2, -1, 2, 1, -3, -1, 4, 0, 0, 3, 0, -6, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_12 : certF 41 12 902 [-3, 2, 2, -6, 5, 0, -3, 4, 3, -4, 1, 4, -5, 0, 0, -1, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_13 : certF 41 13 902 [-1, 3, 0, -2, 2, -2, 0, 6, -1, -5, 0, 0, 0, 3, -5, -4, 4, -3, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_14 : certF 41 14 902 [-2, 6, 0, -4, 4, -4, 0, 1, -2, 1, 0, 0, 0, -5, 1, 3, -3, 5, 2, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_15 : certF 41 15 902 [0, 3, -4, 0, 2, -1, 6, -5, -1, 0, -2, 3, -1, -4, 3, 0, 2, 0, -5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_16 : certF 41 16 902 [-5, 4, 0, 1, -1, 1, 0, -3, 6, -3, 0, 0, 0, 4, -3, 2, -2, -4, 5, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_17 : certF 41 17 902 [0, 5, -3, 0, -4, 2, -1, -1, 2, 0, 4, -6, 2, -3, 5, 0, -4, 0, -1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_18 : certF 41 18 902 [-4, 1, 0, 3, -3, 3, 0, 2, -4, 2, 0, 0, 0, 1, 2, -5, 5, -1, 4, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF41_19 : certF 41 19 902 [1, 0, -4, 2, 0, 1, -5, 0, 0, 5, -2, 3, -1, 4, -3, 4, -2, 3, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_41^n, every n: a Hodge character is paired. -/
theorem paired_char_41 (a : List Nat) (hin : AllIn 40 a) (h : HodgeList 41 a) :
    cnt 1 a = cnt 40 a ∧ cnt 2 a = cnt 39 a ∧ cnt 3 a = cnt 38 a ∧ cnt 4 a = cnt 37 a ∧ cnt 5 a = cnt 36 a ∧ cnt 6 a = cnt 35 a ∧ cnt 7 a = cnt 34 a ∧ cnt 8 a = cnt 33 a ∧ cnt 9 a = cnt 32 a ∧ cnt 10 a = cnt 31 a ∧ cnt 11 a = cnt 30 a ∧ cnt 12 a = cnt 29 a ∧ cnt 13 a = cnt 28 a ∧ cnt 14 a = cnt 27 a ∧ cnt 15 a = cnt 26 a ∧ cnt 16 a = cnt 25 a ∧ cnt 17 a = cnt 24 a ∧ cnt 18 a = cnt 23 a ∧ cnt 19 a = cnt 22 a ∧ cnt 20 a = cnt 21 a :=
  ⟨pair_one 41 0 902 [0, -2, -1, 0, -5, -3, -4, -4, -3, 0, -6, -2, -3, -1, -2, 0, -5, 0, -4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_0 a hin h,
   pair_one 41 1 902 [-2, 0, -3, -4, 0, -2, -1, 0, 0, 1, 4, 5, 2, 3, 6, 3, 4, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_1 a hin h,
   pair_one 41 2 902 [-1, -3, -3, -2, -2, 0, -1, 5, 1, 6, 4, 5, 2, 0, 0, -4, 0, -3, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_2 a hin h,
   pair_one 41 3 902 [0, -4, -2, 0, 1, 5, 3, 3, 5, 0, -1, -4, -6, -2, -4, 0, 1, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_3 a hin h,
   pair_one 41 4 902 [-5, 0, -2, 1, 0, 6, 3, 0, 0, -3, -1, -4, 5, 2, 4, 2, -1, -4, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_4 a hin h,
   pair_one 41 5 902 [-3, -2, 0, 5, 6, 5, 0, -4, -3, -4, 0, 0, 0, -2, -4, -1, 1, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_5 a hin h,
   pair_one 41 6 902 [-4, -1, -1, 3, 3, 0, -4, -2, 4, 2, 5, -2, -3, 0, 0, 6, 0, -1, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_6 a hin h,
   pair_one 41 7 902 [-4, 0, 5, 3, 0, -4, -2, 0, 0, 2, -3, -1, 4, 6, 1, -5, -3, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_7 a hin h,
   pair_one 41 8 902 [-3, 0, 1, 5, 0, -3, 4, 0, 0, -4, -5, 2, 3, -1, -2, -1, 6, 2, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_8 a hin h,
   pair_one 41 9 902 [0, 1, 6, 0, -3, -4, 2, 2, -4, 0, 3, 1, -4, -5, 1, 0, -3, 0, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_9 a hin h,
   pair_one 41 10 902 [-6, 4, 4, -1, -1, 0, 5, -3, -5, 3, 2, -3, 1, 0, 0, -2, 0, 4, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_10 a hin h,
   pair_one 41 11 902 [-2, 5, 5, -4, -4, 0, -2, -1, 2, 1, -3, -1, 4, 0, 0, 3, 0, -6, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_11 a hin h,
   pair_one 41 12 902 [-3, 2, 2, -6, 5, 0, -3, 4, 3, -4, 1, 4, -5, 0, 0, -1, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_12 a hin h,
   pair_one 41 13 902 [-1, 3, 0, -2, 2, -2, 0, 6, -1, -5, 0, 0, 0, 3, -5, -4, 4, -3, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_13 a hin h,
   pair_one 41 14 902 [-2, 6, 0, -4, 4, -4, 0, 1, -2, 1, 0, 0, 0, -5, 1, 3, -3, 5, 2, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_14 a hin h,
   pair_one 41 15 902 [0, 3, -4, 0, 2, -1, 6, -5, -1, 0, -2, 3, -1, -4, 3, 0, 2, 0, -5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_15 a hin h,
   pair_one 41 16 902 [-5, 4, 0, 1, -1, 1, 0, -3, 6, -3, 0, 0, 0, 4, -3, 2, -2, -4, 5, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_16 a hin h,
   pair_one 41 17 902 [0, 5, -3, 0, -4, 2, -1, -1, 2, 0, 4, -6, 2, -3, 5, 0, -4, 0, -1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_17 a hin h,
   pair_one 41 18 902 [-4, 1, 0, 3, -3, 3, 0, 2, -4, 2, 0, 0, 0, 1, 2, -5, 5, -1, 4, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_18 a hin h,
   pair_one 41 19 902 [1, 0, -4, 2, 0, 1, -5, 0, 0, 5, -2, 3, -1, 4, -3, 4, -2, 3, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF41_19 a hin h⟩

set_option maxHeartbeats 0 in
theorem certF43_0 : certF 43 0 18146 [-26, 15, -43, -33, -34, -32, -58, -54, -63, -94, -110, -14, -88, 1, -40, -50, -67, 12, -73, 38, -31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_1 : certF 43 1 18146 [15, -33, -32, -54, -94, -14, 1, -50, 12, 38, 31, 73, 67, 40, 88, 110, 63, 58, 34, 43, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_2 : certF 43 2 18146 [-43, -32, -63, -14, -40, 12, -31, 73, 50, 88, 94, 58, 33, 26, 15, -34, -54, -110, 1, -67, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_3 : certF 43 3 18146 [-33, -54, -14, -50, 38, 73, 40, 110, 58, 43, -26, -34, -63, -88, -67, -31, -12, -1, 94, 32, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_4 : certF 43 4 18146 [-34, -94, -40, 38, -12, 88, 54, 43, 15, -58, -14, -67, 31, 50, 110, 32, 26, -33, -63, 1, -73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_5 : certF 43 5 18146 [-32, -14, 12, 73, 88, 58, 26, -34, -110, -67, -38, -1, 54, -15, -33, -94, -50, 31, 40, 63, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_6 : certF 43 6 18146 [-58, 1, -31, 40, 54, 26, -32, -88, 38, 50, 63, -15, -34, -14, -73, 67, 94, 43, -33, -110, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_7 : certF 43 7 18146 [-54, -50, 73, 110, 43, -34, -88, -31, -1, 32, 15, -94, 12, 67, 63, 26, -58, -40, -38, 14, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_8 : certF 43 8 18146 [-63, 12, 50, 58, 15, -110, 38, -1, 34, -33, -88, 31, 14, 43, -32, -40, 73, 94, 26, -54, -67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_9 : certF 43 9 18146 [-94, 38, 88, 43, -58, -67, 50, 32, -33, 1, 73, 63, -26, -110, -31, 14, -15, -54, 12, 40, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_10 : certF 43 10 18146 [-110, 31, 94, -26, -14, -38, 63, 15, -88, 73, 54, -43, 1, -12, 58, -33, -40, 67, 32, -34, -50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_11 : certF 43 11 18146 [-14, 73, 58, -34, -67, -1, -15, -94, 31, 63, -43, -40, 50, 33, -54, 38, 110, -26, -88, -12, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_12 : certF 43 12 18146 [-88, 67, 33, -63, 31, 54, -34, 12, 14, -26, 1, 50, 43, -94, -38, 58, -32, -73, 110, 15, -40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_13 : certF 43 13 18146 [1, 40, 26, -88, 50, -15, -14, 67, 43, -110, -12, 33, -94, 73, 34, -63, -38, 32, -54, 31, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_14 : certF 43 14 18146 [-40, 88, 15, -67, 110, -33, -73, 63, -32, -31, 58, -54, -38, 34, -94, -12, 43, -14, 50, 26, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_15 : certF 43 15 18146 [-50, 110, -34, -31, 32, -94, 67, 26, -40, 14, -33, 38, 58, -63, -12, -15, 1, 88, -43, -73, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_16 : certF 43 16 18146 [-67, 63, -54, -12, 26, -50, 94, -58, 73, -15, -40, 110, -32, -38, 43, 1, 14, -34, 31, 33, -88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_17 : certF 43 17 18146 [12, 58, -110, -1, -33, 31, 43, -40, 94, -54, 67, -26, -73, 32, -14, 88, -34, -38, -15, -50, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_18 : certF 43 18 18146 [-73, 34, 1, 94, -63, 40, -33, -38, 26, 12, 32, -88, 110, -54, 50, -43, 31, -15, -67, 58, -14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_19 : certF 43 19 18146 [38, 43, -67, 32, 1, 63, -110, 14, -54, 40, -34, -12, 15, 31, 26, -73, 33, -50, 58, -88, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF43_20 : certF 43 20 18146 [-31, 26, 38, -15, -73, 43, 12, 33, -67, 34, -50, 32, -40, 58, 1, 54, -88, 63, -14, 94, -110, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_43^n, every n: a Hodge character is paired. -/
theorem paired_char_43 (a : List Nat) (hin : AllIn 42 a) (h : HodgeList 43 a) :
    cnt 1 a = cnt 42 a ∧ cnt 2 a = cnt 41 a ∧ cnt 3 a = cnt 40 a ∧ cnt 4 a = cnt 39 a ∧ cnt 5 a = cnt 38 a ∧ cnt 6 a = cnt 37 a ∧ cnt 7 a = cnt 36 a ∧ cnt 8 a = cnt 35 a ∧ cnt 9 a = cnt 34 a ∧ cnt 10 a = cnt 33 a ∧ cnt 11 a = cnt 32 a ∧ cnt 12 a = cnt 31 a ∧ cnt 13 a = cnt 30 a ∧ cnt 14 a = cnt 29 a ∧ cnt 15 a = cnt 28 a ∧ cnt 16 a = cnt 27 a ∧ cnt 17 a = cnt 26 a ∧ cnt 18 a = cnt 25 a ∧ cnt 19 a = cnt 24 a ∧ cnt 20 a = cnt 23 a ∧ cnt 21 a = cnt 22 a :=
  ⟨pair_one 43 0 18146 [-26, 15, -43, -33, -34, -32, -58, -54, -63, -94, -110, -14, -88, 1, -40, -50, -67, 12, -73, 38, -31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_0 a hin h,
   pair_one 43 1 18146 [15, -33, -32, -54, -94, -14, 1, -50, 12, 38, 31, 73, 67, 40, 88, 110, 63, 58, 34, 43, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_1 a hin h,
   pair_one 43 2 18146 [-43, -32, -63, -14, -40, 12, -31, 73, 50, 88, 94, 58, 33, 26, 15, -34, -54, -110, 1, -67, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_2 a hin h,
   pair_one 43 3 18146 [-33, -54, -14, -50, 38, 73, 40, 110, 58, 43, -26, -34, -63, -88, -67, -31, -12, -1, 94, 32, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_3 a hin h,
   pair_one 43 4 18146 [-34, -94, -40, 38, -12, 88, 54, 43, 15, -58, -14, -67, 31, 50, 110, 32, 26, -33, -63, 1, -73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_4 a hin h,
   pair_one 43 5 18146 [-32, -14, 12, 73, 88, 58, 26, -34, -110, -67, -38, -1, 54, -15, -33, -94, -50, 31, 40, 63, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_5 a hin h,
   pair_one 43 6 18146 [-58, 1, -31, 40, 54, 26, -32, -88, 38, 50, 63, -15, -34, -14, -73, 67, 94, 43, -33, -110, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_6 a hin h,
   pair_one 43 7 18146 [-54, -50, 73, 110, 43, -34, -88, -31, -1, 32, 15, -94, 12, 67, 63, 26, -58, -40, -38, 14, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_7 a hin h,
   pair_one 43 8 18146 [-63, 12, 50, 58, 15, -110, 38, -1, 34, -33, -88, 31, 14, 43, -32, -40, 73, 94, 26, -54, -67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_8 a hin h,
   pair_one 43 9 18146 [-94, 38, 88, 43, -58, -67, 50, 32, -33, 1, 73, 63, -26, -110, -31, 14, -15, -54, 12, 40, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_9 a hin h,
   pair_one 43 10 18146 [-110, 31, 94, -26, -14, -38, 63, 15, -88, 73, 54, -43, 1, -12, 58, -33, -40, 67, 32, -34, -50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_10 a hin h,
   pair_one 43 11 18146 [-14, 73, 58, -34, -67, -1, -15, -94, 31, 63, -43, -40, 50, 33, -54, 38, 110, -26, -88, -12, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_11 a hin h,
   pair_one 43 12 18146 [-88, 67, 33, -63, 31, 54, -34, 12, 14, -26, 1, 50, 43, -94, -38, 58, -32, -73, 110, 15, -40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_12 a hin h,
   pair_one 43 13 18146 [1, 40, 26, -88, 50, -15, -14, 67, 43, -110, -12, 33, -94, 73, 34, -63, -38, 32, -54, 31, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_13 a hin h,
   pair_one 43 14 18146 [-40, 88, 15, -67, 110, -33, -73, 63, -32, -31, 58, -54, -38, 34, -94, -12, 43, -14, 50, 26, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_14 a hin h,
   pair_one 43 15 18146 [-50, 110, -34, -31, 32, -94, 67, 26, -40, 14, -33, 38, 58, -63, -12, -15, 1, 88, -43, -73, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_15 a hin h,
   pair_one 43 16 18146 [-67, 63, -54, -12, 26, -50, 94, -58, 73, -15, -40, 110, -32, -38, 43, 1, 14, -34, 31, 33, -88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_16 a hin h,
   pair_one 43 17 18146 [12, 58, -110, -1, -33, 31, 43, -40, 94, -54, 67, -26, -73, 32, -14, 88, -34, -38, -15, -50, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_17 a hin h,
   pair_one 43 18 18146 [-73, 34, 1, 94, -63, 40, -33, -38, 26, 12, 32, -88, 110, -54, 50, -43, 31, -15, -67, 58, -14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_18 a hin h,
   pair_one 43 19 18146 [38, 43, -67, 32, 1, 63, -110, 14, -54, 40, -34, -12, 15, 31, 26, -73, 33, -50, 58, -88, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_19 a hin h,
   pair_one 43 20 18146 [-31, 26, 38, -15, -73, 43, 12, 33, -67, 34, -50, 32, -40, 58, 1, 54, -88, 63, -14, 94, -110, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF43_20 a hin h⟩

set_option maxHeartbeats 0 in
theorem certF47_0 : certF 47 0 65330 [-1, -91, -116, 59, -199, -131, -216, -191, -251, -39, -214, -106, -244, -196, -149, -6, -341, 94, -234, -74, -36, -14, -84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_1 : certF 47 1 65330 [-91, 59, -131, -191, -39, -106, -196, -6, 94, -74, -14, 84, 36, 234, 341, 149, 244, 214, 251, 216, 199, 116, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_2 : certF 47 2 65330 [-116, -131, -251, -106, -149, 94, -36, 84, 74, 341, 196, 214, 191, 199, 91, -1, 59, -216, -39, -244, -6, -234, -14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_3 : certF 47 3 65330 [59, -191, -106, -6, -74, 84, 234, 149, 214, 216, 116, -1, -199, -251, -244, -341, -36, 14, -94, 196, 39, 131, 91, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_4 : certF 47 4 65330 [-199, -39, -149, -74, 14, 341, 106, 216, 91, -116, -191, -244, 94, -84, 234, 196, 251, -59, -1, -131, -214, -6, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_5 : certF 47 5 65330 [-131, -106, 94, 84, 341, 214, 199, -1, -216, -244, -234, 14, 6, 39, -59, -91, -191, -196, -74, 36, 149, 251, 116, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_6 : certF 47 6 65330 [-216, -196, -36, 234, 106, 199, -91, -251, -6, -84, 341, 39, 116, 59, -214, 94, 14, 149, 191, 1, -131, -244, -74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_7 : certF 47 7 65330 [-191, -6, 84, 149, 216, -1, -251, -341, 14, 196, 131, -91, -39, 94, 36, 244, 199, -116, -214, -234, 74, 106, -59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_8 : certF 47 8 65330 [-251, 94, 74, 214, 91, -216, -6, 14, 244, -59, -199, -196, -84, 149, 131, -116, -106, -36, 341, 191, -1, -39, -234, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_9 : certF 47 9 65330 [-39, -74, 341, 216, -116, -244, -84, 196, -59, -131, -6, 36, 214, 1, -251, -234, -94, 191, -91, -106, -14, 149, 199, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_10 : certF 47 10 65330 [-214, -14, 196, 116, -191, -234, 341, 131, -199, -6, 74, 251, -91, -244, 84, 106, 1, -39, -36, 149, -59, -216, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_11 : certF 47 11 65330 [-106, 84, 214, -1, -244, 14, 39, -91, -196, 36, 251, -116, -149, 74, 191, 59, -6, 234, 216, -199, -341, -94, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_12 : certF 47 12 65330 [-244, 36, 191, -199, 94, 6, 116, -39, -84, 214, -91, -149, 234, 131, -216, -74, 196, 1, -106, 14, 251, 59, -341, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_13 : certF 47 13 65330 [-196, 234, 199, -251, -84, 39, 59, 94, 149, 1, -244, 74, 131, -191, -14, 214, -116, -341, 6, 91, -106, 36, 216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_14 : certF 47 14 65330 [-149, 341, 91, -244, 234, -59, -214, 36, 131, -251, 84, 191, -216, -14, 39, -199, -74, 106, -116, 94, 196, -1, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_15 : certF 47 15 65330 [-6, 149, -1, -341, 196, -91, 94, 244, -116, -234, 106, 59, -74, 214, -199, -36, 39, -131, -14, 251, -216, -84, 191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_16 : certF 47 16 65330 [-341, 244, 59, -36, 251, -191, 14, 199, -106, -94, 1, -6, 196, -116, -74, 39, -216, 84, 131, -214, 234, 91, -149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_17 : certF 47 17 65330 [94, 214, -216, 14, -59, -196, 149, -116, -36, 191, -39, 234, 1, -341, 106, -131, 84, 199, -244, 6, -91, -74, 251, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_18 : certF 47 18 65330 [-234, 251, -39, -94, -1, -74, 191, -214, 341, -91, -36, 216, -106, 6, -116, -14, 131, -244, 149, 59, -84, 199, -196, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_19 : certF 47 19 65330 [-74, 216, -244, 196, -131, 36, 1, -234, 191, -106, 149, -199, 14, 91, 94, 251, -214, 6, 59, 84, 116, -341, 39, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_20 : certF 47 20 65330 [-36, 199, -6, 39, -214, 149, -131, 74, -1, -14, -59, -341, 251, -106, 196, -216, 234, -91, -84, 116, 94, 191, -244, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_21 : certF 47 21 65330 [-14, 116, -234, 131, -6, 251, -244, 106, -39, 149, -216, -94, 59, 36, -1, -84, 91, -74, 199, -341, 191, -196, 214, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
set_option maxHeartbeats 0 in
theorem certF47_22 : certF 47 22 65330 [-84, 1, -14, 91, -36, 116, -74, -59, -234, 199, 94, 131, -341, 216, -6, 191, -149, 251, -196, 39, -244, 214, -106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_47^n, every n: a Hodge character is paired. -/
theorem paired_char_47 (a : List Nat) (hin : AllIn 46 a) (h : HodgeList 47 a) :
    cnt 1 a = cnt 46 a ∧ cnt 2 a = cnt 45 a ∧ cnt 3 a = cnt 44 a ∧ cnt 4 a = cnt 43 a ∧ cnt 5 a = cnt 42 a ∧ cnt 6 a = cnt 41 a ∧ cnt 7 a = cnt 40 a ∧ cnt 8 a = cnt 39 a ∧ cnt 9 a = cnt 38 a ∧ cnt 10 a = cnt 37 a ∧ cnt 11 a = cnt 36 a ∧ cnt 12 a = cnt 35 a ∧ cnt 13 a = cnt 34 a ∧ cnt 14 a = cnt 33 a ∧ cnt 15 a = cnt 32 a ∧ cnt 16 a = cnt 31 a ∧ cnt 17 a = cnt 30 a ∧ cnt 18 a = cnt 29 a ∧ cnt 19 a = cnt 28 a ∧ cnt 20 a = cnt 27 a ∧ cnt 21 a = cnt 26 a ∧ cnt 22 a = cnt 25 a ∧ cnt 23 a = cnt 24 a :=
  ⟨pair_one 47 0 65330 [-1, -91, -116, 59, -199, -131, -216, -191, -251, -39, -214, -106, -244, -196, -149, -6, -341, 94, -234, -74, -36, -14, -84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_0 a hin h,
   pair_one 47 1 65330 [-91, 59, -131, -191, -39, -106, -196, -6, 94, -74, -14, 84, 36, 234, 341, 149, 244, 214, 251, 216, 199, 116, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_1 a hin h,
   pair_one 47 2 65330 [-116, -131, -251, -106, -149, 94, -36, 84, 74, 341, 196, 214, 191, 199, 91, -1, 59, -216, -39, -244, -6, -234, -14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_2 a hin h,
   pair_one 47 3 65330 [59, -191, -106, -6, -74, 84, 234, 149, 214, 216, 116, -1, -199, -251, -244, -341, -36, 14, -94, 196, 39, 131, 91, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_3 a hin h,
   pair_one 47 4 65330 [-199, -39, -149, -74, 14, 341, 106, 216, 91, -116, -191, -244, 94, -84, 234, 196, 251, -59, -1, -131, -214, -6, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_4 a hin h,
   pair_one 47 5 65330 [-131, -106, 94, 84, 341, 214, 199, -1, -216, -244, -234, 14, 6, 39, -59, -91, -191, -196, -74, 36, 149, 251, 116, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_5 a hin h,
   pair_one 47 6 65330 [-216, -196, -36, 234, 106, 199, -91, -251, -6, -84, 341, 39, 116, 59, -214, 94, 14, 149, 191, 1, -131, -244, -74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_6 a hin h,
   pair_one 47 7 65330 [-191, -6, 84, 149, 216, -1, -251, -341, 14, 196, 131, -91, -39, 94, 36, 244, 199, -116, -214, -234, 74, 106, -59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_7 a hin h,
   pair_one 47 8 65330 [-251, 94, 74, 214, 91, -216, -6, 14, 244, -59, -199, -196, -84, 149, 131, -116, -106, -36, 341, 191, -1, -39, -234, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_8 a hin h,
   pair_one 47 9 65330 [-39, -74, 341, 216, -116, -244, -84, 196, -59, -131, -6, 36, 214, 1, -251, -234, -94, 191, -91, -106, -14, 149, 199, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_9 a hin h,
   pair_one 47 10 65330 [-214, -14, 196, 116, -191, -234, 341, 131, -199, -6, 74, 251, -91, -244, 84, 106, 1, -39, -36, 149, -59, -216, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_10 a hin h,
   pair_one 47 11 65330 [-106, 84, 214, -1, -244, 14, 39, -91, -196, 36, 251, -116, -149, 74, 191, 59, -6, 234, 216, -199, -341, -94, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_11 a hin h,
   pair_one 47 12 65330 [-244, 36, 191, -199, 94, 6, 116, -39, -84, 214, -91, -149, 234, 131, -216, -74, 196, 1, -106, 14, 251, 59, -341, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_12 a hin h,
   pair_one 47 13 65330 [-196, 234, 199, -251, -84, 39, 59, 94, 149, 1, -244, 74, 131, -191, -14, 214, -116, -341, 6, 91, -106, 36, 216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_13 a hin h,
   pair_one 47 14 65330 [-149, 341, 91, -244, 234, -59, -214, 36, 131, -251, 84, 191, -216, -14, 39, -199, -74, 106, -116, 94, 196, -1, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_14 a hin h,
   pair_one 47 15 65330 [-6, 149, -1, -341, 196, -91, 94, 244, -116, -234, 106, 59, -74, 214, -199, -36, 39, -131, -14, 251, -216, -84, 191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_15 a hin h,
   pair_one 47 16 65330 [-341, 244, 59, -36, 251, -191, 14, 199, -106, -94, 1, -6, 196, -116, -74, 39, -216, 84, 131, -214, 234, 91, -149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_16 a hin h,
   pair_one 47 17 65330 [94, 214, -216, 14, -59, -196, 149, -116, -36, 191, -39, 234, 1, -341, 106, -131, 84, 199, -244, 6, -91, -74, 251, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_17 a hin h,
   pair_one 47 18 65330 [-234, 251, -39, -94, -1, -74, 191, -214, 341, -91, -36, 216, -106, 6, -116, -14, 131, -244, 149, 59, -84, 199, -196, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_18 a hin h,
   pair_one 47 19 65330 [-74, 216, -244, 196, -131, 36, 1, -234, 191, -106, 149, -199, 14, 91, 94, 251, -214, 6, 59, 84, 116, -341, 39, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_19 a hin h,
   pair_one 47 20 65330 [-36, 199, -6, 39, -214, 149, -131, 74, -1, -14, -59, -341, 251, -106, 196, -216, 234, -91, -84, 116, 94, 191, -244, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_20 a hin h,
   pair_one 47 21 65330 [-14, 116, -234, 131, -6, 251, -244, 106, -39, 149, -216, -94, 59, 36, -1, -84, 91, -74, 199, -341, 191, -196, 214, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_21 a hin h,
   pair_one 47 22 65330 [-84, 1, -14, 91, -36, 116, -74, -59, -234, 199, 94, 131, -341, 216, -6, 191, -149, 251, -196, 39, -244, 214, -106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF47_22 a hin h⟩

end FermatPrimes2

#print axioms FermatPrimes2.certF17_0
#print axioms FermatPrimes2.certF17_1
#print axioms FermatPrimes2.certF17_2
#print axioms FermatPrimes2.certF17_3
#print axioms FermatPrimes2.certF17_4
#print axioms FermatPrimes2.certF17_5
#print axioms FermatPrimes2.certF17_6
#print axioms FermatPrimes2.certF17_7
#print axioms FermatPrimes2.paired_char_17
#print axioms FermatPrimes2.certF19_0
#print axioms FermatPrimes2.certF19_1
#print axioms FermatPrimes2.certF19_2
#print axioms FermatPrimes2.certF19_3
#print axioms FermatPrimes2.certF19_4
#print axioms FermatPrimes2.certF19_5
#print axioms FermatPrimes2.certF19_6
#print axioms FermatPrimes2.certF19_7
#print axioms FermatPrimes2.certF19_8
#print axioms FermatPrimes2.paired_char_19
#print axioms FermatPrimes2.certF23_0
#print axioms FermatPrimes2.certF23_1
#print axioms FermatPrimes2.certF23_2
#print axioms FermatPrimes2.certF23_3
#print axioms FermatPrimes2.certF23_4
#print axioms FermatPrimes2.certF23_5
#print axioms FermatPrimes2.certF23_6
#print axioms FermatPrimes2.certF23_7
#print axioms FermatPrimes2.certF23_8
#print axioms FermatPrimes2.certF23_9
#print axioms FermatPrimes2.certF23_10
#print axioms FermatPrimes2.paired_char_23
#print axioms FermatPrimes2.certF29_0
#print axioms FermatPrimes2.certF29_1
#print axioms FermatPrimes2.certF29_2
#print axioms FermatPrimes2.certF29_3
#print axioms FermatPrimes2.certF29_4
#print axioms FermatPrimes2.certF29_5
#print axioms FermatPrimes2.certF29_6
#print axioms FermatPrimes2.certF29_7
#print axioms FermatPrimes2.certF29_8
#print axioms FermatPrimes2.certF29_9
#print axioms FermatPrimes2.certF29_10
#print axioms FermatPrimes2.certF29_11
#print axioms FermatPrimes2.certF29_12
#print axioms FermatPrimes2.certF29_13
#print axioms FermatPrimes2.paired_char_29
#print axioms FermatPrimes2.certF31_0
#print axioms FermatPrimes2.certF31_1
#print axioms FermatPrimes2.certF31_2
#print axioms FermatPrimes2.certF31_3
#print axioms FermatPrimes2.certF31_4
#print axioms FermatPrimes2.certF31_5
#print axioms FermatPrimes2.certF31_6
#print axioms FermatPrimes2.certF31_7
#print axioms FermatPrimes2.certF31_8
#print axioms FermatPrimes2.certF31_9
#print axioms FermatPrimes2.certF31_10
#print axioms FermatPrimes2.certF31_11
#print axioms FermatPrimes2.certF31_12
#print axioms FermatPrimes2.certF31_13
#print axioms FermatPrimes2.certF31_14
#print axioms FermatPrimes2.paired_char_31
#print axioms FermatPrimes2.certF37_0
#print axioms FermatPrimes2.certF37_1
#print axioms FermatPrimes2.certF37_2
#print axioms FermatPrimes2.certF37_3
#print axioms FermatPrimes2.certF37_4
#print axioms FermatPrimes2.certF37_5
#print axioms FermatPrimes2.certF37_6
#print axioms FermatPrimes2.certF37_7
#print axioms FermatPrimes2.certF37_8
#print axioms FermatPrimes2.certF37_9
#print axioms FermatPrimes2.certF37_10
#print axioms FermatPrimes2.certF37_11
#print axioms FermatPrimes2.certF37_12
#print axioms FermatPrimes2.certF37_13
#print axioms FermatPrimes2.certF37_14
#print axioms FermatPrimes2.certF37_15
#print axioms FermatPrimes2.certF37_16
#print axioms FermatPrimes2.certF37_17
#print axioms FermatPrimes2.paired_char_37
#print axioms FermatPrimes2.certF41_0
#print axioms FermatPrimes2.certF41_1
#print axioms FermatPrimes2.certF41_2
#print axioms FermatPrimes2.certF41_3
#print axioms FermatPrimes2.certF41_4
#print axioms FermatPrimes2.certF41_5
#print axioms FermatPrimes2.certF41_6
#print axioms FermatPrimes2.certF41_7
#print axioms FermatPrimes2.certF41_8
#print axioms FermatPrimes2.certF41_9
#print axioms FermatPrimes2.certF41_10
#print axioms FermatPrimes2.certF41_11
#print axioms FermatPrimes2.certF41_12
#print axioms FermatPrimes2.certF41_13
#print axioms FermatPrimes2.certF41_14
#print axioms FermatPrimes2.certF41_15
#print axioms FermatPrimes2.certF41_16
#print axioms FermatPrimes2.certF41_17
#print axioms FermatPrimes2.certF41_18
#print axioms FermatPrimes2.certF41_19
#print axioms FermatPrimes2.paired_char_41
#print axioms FermatPrimes2.certF43_0
#print axioms FermatPrimes2.certF43_1
#print axioms FermatPrimes2.certF43_2
#print axioms FermatPrimes2.certF43_3
#print axioms FermatPrimes2.certF43_4
#print axioms FermatPrimes2.certF43_5
#print axioms FermatPrimes2.certF43_6
#print axioms FermatPrimes2.certF43_7
#print axioms FermatPrimes2.certF43_8
#print axioms FermatPrimes2.certF43_9
#print axioms FermatPrimes2.certF43_10
#print axioms FermatPrimes2.certF43_11
#print axioms FermatPrimes2.certF43_12
#print axioms FermatPrimes2.certF43_13
#print axioms FermatPrimes2.certF43_14
#print axioms FermatPrimes2.certF43_15
#print axioms FermatPrimes2.certF43_16
#print axioms FermatPrimes2.certF43_17
#print axioms FermatPrimes2.certF43_18
#print axioms FermatPrimes2.certF43_19
#print axioms FermatPrimes2.certF43_20
#print axioms FermatPrimes2.paired_char_43
#print axioms FermatPrimes2.certF47_0
#print axioms FermatPrimes2.certF47_1
#print axioms FermatPrimes2.certF47_2
#print axioms FermatPrimes2.certF47_3
#print axioms FermatPrimes2.certF47_4
#print axioms FermatPrimes2.certF47_5
#print axioms FermatPrimes2.certF47_6
#print axioms FermatPrimes2.certF47_7
#print axioms FermatPrimes2.certF47_8
#print axioms FermatPrimes2.certF47_9
#print axioms FermatPrimes2.certF47_10
#print axioms FermatPrimes2.certF47_11
#print axioms FermatPrimes2.certF47_12
#print axioms FermatPrimes2.certF47_13
#print axioms FermatPrimes2.certF47_14
#print axioms FermatPrimes2.certF47_15
#print axioms FermatPrimes2.certF47_16
#print axioms FermatPrimes2.certF47_17
#print axioms FermatPrimes2.certF47_18
#print axioms FermatPrimes2.certF47_19
#print axioms FermatPrimes2.certF47_20
#print axioms FermatPrimes2.certF47_21
#print axioms FermatPrimes2.certF47_22
#print axioms FermatPrimes2.paired_char_47
