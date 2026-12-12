/-
  hodge/Len6Explain.lean — T41 cycle 811 (goal G519): the indecomposable length-6 characters of the Fermat
  fourfolds of degree 15 and 18 (Len6Decomp2: 2 unit-orbits at m = 15, 3 at m = 18) are all explained by the
  proved rules: [1, 4, 7, 10, 10, 13] (m = 15) is QFam(q = 5, k = 3, a = 1); the other four orbit representatives
  are glued (Glue) from two shorter characters along {z, m − z}, both of which are family twists or Triple-type
  (computation). Leaves by rfl.

  Lean 4 core plus hodge/Glue, hodge/QFam, rfl.
-/
import hodge.Glue

namespace Len6Explain
open Indecomp Glue PermSum QFam

theorem fam15 : bal (5 * 3) (gl (fun i => 1 + i * 3) 5 ++ [5 * 3 - 5 * 1]) = true :=
  qfam_bal 5 3 1 (Nat.succ_pos 4) (Nat.succ_pos 0) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true rfl))

theorem fam15_list : gl (fun i => 1 + i * 3) 5 ++ [5 * 3 - 5 * 1] = [13, 10, 7, 4, 1, 10] := rfl

set_option maxRecDepth 100000 in
theorem glue15_0 : bal 15 ([1, 11, 12] ++ [2, 7, 12]) = true :=
  glue 14 6 [1, 11, 12] [2, 7, 12] (Nat.succ_pos 5) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 6) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem glue18_1 : bal 18 ([1, 16] ++ [1, 7, 14, 15]) = true :=
  glue 17 10 [1, 16] [1, 7, 14, 15] (Nat.succ_pos 9) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 10) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem glue18_2 : bal 18 ([1, 10] ++ [1, 13, 14, 15]) = true :=
  glue 17 16 [1, 10] [1, 13, 14, 15] (Nat.succ_pos 15) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem glue18_3 : bal 18 ([2, 14] ++ [1, 8, 14, 15]) = true :=
  glue 17 11 [2, 14] [1, 8, 14, 15] (Nat.succ_pos 10) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 11) (Nat.le_of_ble_eq_true rfl)) rfl rfl

end Len6Explain

#print axioms Len6Explain.fam15
#print axioms Len6Explain.fam15_list
#print axioms Len6Explain.glue15_0
#print axioms Len6Explain.glue18_1
#print axioms Len6Explain.glue18_2
#print axioms Len6Explain.glue18_3
