/-
  hodge/Glue4.lean — T41 cycle 828 (goal G538): length-4 indecomposable characters outside the QFam / QFamHalf
  families. Computation (m ≤ 30): 180 such characters, 156 of them glued (Glue) from two balanced length-3
  characters along {z, m − z}; the other 24 occur at odd m (no balanced odd-length pieces there). Here: the four
  at m = 12 and examples at m = 18, 20, glued with rfl leaves. (Surface classes: algebraic by Lefschetz (1,1).)

  Lean 4 core plus hodge/Glue, rfl.
-/
import hodge.Glue

namespace Glue4
open Indecomp Glue

set_option maxRecDepth 100000 in
theorem g4_12_0 : bal 12 ([1, 9] ++ [4, 10]) = true :=
  glue 11 8 [1, 9] [4, 10] (Nat.succ_pos 7) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 8) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem g4_12_1 : bal 12 ([2, 8] ++ [3, 11]) = true :=
  glue 11 8 [2, 8] [3, 11] (Nat.succ_pos 7) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 8) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem g4_12_2 : bal 12 ([2, 5] ++ [8, 9]) = true :=
  glue 11 11 [2, 5] [8, 9] (Nat.succ_pos 10) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 11) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem g4_12_3 : bal 12 ([3, 4] ++ [7, 10]) = true :=
  glue 11 11 [3, 4] [7, 10] (Nat.succ_pos 10) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 11) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem g4_18_4 : bal 18 ([1, 14] ++ [6, 15]) = true :=
  glue 17 12 [1, 14] [6, 15] (Nat.succ_pos 11) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 12) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem g4_20_5 : bal 20 ([1, 17] ++ [4, 18]) = true :=
  glue 19 12 [1, 17] [4, 18] (Nat.succ_pos 11) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 12) (Nat.le_of_ble_eq_true rfl)) rfl rfl

end Glue4

#print axioms Glue4.g4_12_0
#print axioms Glue4.g4_12_1
#print axioms Glue4.g4_12_2
#print axioms Glue4.g4_12_3
#print axioms Glue4.g4_18_4
#print axioms Glue4.g4_20_5
