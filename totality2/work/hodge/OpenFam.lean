/-
  hodge/OpenFam.lean — T41 cycle 771 (goal G479b): the unreached orbits of Open148 that are QFamHalf instances
  (q = 4): all of m = 148 (1 orbit) and m = 152 (2 orbits), one of the 6 at m = 140, three of the 50 at m = 144
  (a = 1, 2, 3 at k = 36). For each, the family list (as computed by gl) and its balance from QFamHalf.qfam_half.

  Lean 4 core plus hodge/QFamHalf, rfl for the list values.
-/
import hodge.QFamHalf

namespace OpenFam
open Indecomp PermSum QFamHalf

theorem f140_1_list : gl (fun i => 1 + i * 35) 4 ++ [70 + 4 * 1, (70 + 70) - (4 * 1 + 4 * 1)] = [106, 71, 36, 1, 74, 132] := rfl
theorem f140_1 : bal (4 * 35) (gl (fun i => 1 + i * 35) 4 ++ [70 + 4 * 1, (70 + 70) - (4 * 1 + 4 * 1)]) = true :=
  qfam_half 4 35 1 70 (Nat.succ_pos 3) rfl (Nat.succ_pos 0) (by show 1 < 35; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true rfl)) (Nat.succ_pos 3) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_of_ble_eq_true rfl))
theorem f144_1_list : gl (fun i => 1 + i * 36) 4 ++ [72 + 4 * 1, (72 + 72) - (4 * 1 + 4 * 1)] = [109, 73, 37, 1, 76, 136] := rfl
theorem f144_1 : bal (4 * 36) (gl (fun i => 1 + i * 36) 4 ++ [72 + 4 * 1, (72 + 72) - (4 * 1 + 4 * 1)]) = true :=
  qfam_half 4 36 1 72 (Nat.succ_pos 3) rfl (Nat.succ_pos 0) (by show 1 < 36; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true rfl)) (Nat.succ_pos 3) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_of_ble_eq_true rfl))
theorem f144_2_list : gl (fun i => 2 + i * 36) 4 ++ [72 + 4 * 2, (72 + 72) - (4 * 2 + 4 * 2)] = [110, 74, 38, 2, 80, 128] := rfl
theorem f144_2 : bal (4 * 36) (gl (fun i => 2 + i * 36) 4 ++ [72 + 4 * 2, (72 + 72) - (4 * 2 + 4 * 2)]) = true :=
  qfam_half 4 36 2 72 (Nat.succ_pos 3) rfl (Nat.succ_pos 1) (by show 2 < 36; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_of_ble_eq_true rfl)) (Nat.succ_pos 7) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 8) (Nat.le_of_ble_eq_true rfl))
theorem f144_3_list : gl (fun i => 3 + i * 36) 4 ++ [72 + 4 * 3, (72 + 72) - (4 * 3 + 4 * 3)] = [111, 75, 39, 3, 84, 120] := rfl
theorem f144_3 : bal (4 * 36) (gl (fun i => 3 + i * 36) 4 ++ [72 + 4 * 3, (72 + 72) - (4 * 3 + 4 * 3)]) = true :=
  qfam_half 4 36 3 72 (Nat.succ_pos 3) rfl (Nat.succ_pos 2) (by show 3 < 36; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_of_ble_eq_true rfl)) (Nat.succ_pos 11) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 12) (Nat.le_of_ble_eq_true rfl))
theorem f148_1_list : gl (fun i => 1 + i * 37) 4 ++ [74 + 4 * 1, (74 + 74) - (4 * 1 + 4 * 1)] = [112, 75, 38, 1, 78, 140] := rfl
theorem f148_1 : bal (4 * 37) (gl (fun i => 1 + i * 37) 4 ++ [74 + 4 * 1, (74 + 74) - (4 * 1 + 4 * 1)]) = true :=
  qfam_half 4 37 1 74 (Nat.succ_pos 3) rfl (Nat.succ_pos 0) (by show 1 < 37; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true rfl)) (Nat.succ_pos 3) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_of_ble_eq_true rfl))
theorem f152_1_list : gl (fun i => 1 + i * 38) 4 ++ [76 + 4 * 1, (76 + 76) - (4 * 1 + 4 * 1)] = [115, 77, 39, 1, 80, 144] := rfl
theorem f152_1 : bal (4 * 38) (gl (fun i => 1 + i * 38) 4 ++ [76 + 4 * 1, (76 + 76) - (4 * 1 + 4 * 1)]) = true :=
  qfam_half 4 38 1 76 (Nat.succ_pos 3) rfl (Nat.succ_pos 0) (by show 1 < 38; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true rfl)) (Nat.succ_pos 3) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_of_ble_eq_true rfl))
theorem f152_2_list : gl (fun i => 2 + i * 38) 4 ++ [76 + 4 * 2, (76 + 76) - (4 * 2 + 4 * 2)] = [116, 78, 40, 2, 84, 136] := rfl
theorem f152_2 : bal (4 * 38) (gl (fun i => 2 + i * 38) 4 ++ [76 + 4 * 2, (76 + 76) - (4 * 2 + 4 * 2)]) = true :=
  qfam_half 4 38 2 76 (Nat.succ_pos 3) rfl (Nat.succ_pos 1) (by show 2 < 38; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_of_ble_eq_true rfl)) (Nat.succ_pos 7) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 8) (Nat.le_of_ble_eq_true rfl))

end OpenFam

#print axioms OpenFam.f140_1_list
#print axioms OpenFam.f140_1
#print axioms OpenFam.f144_1_list
#print axioms OpenFam.f144_1
#print axioms OpenFam.f144_2_list
#print axioms OpenFam.f144_2
#print axioms OpenFam.f144_3_list
#print axioms OpenFam.f144_3
#print axioms OpenFam.f148_1_list
#print axioms OpenFam.f148_1
#print axioms OpenFam.f152_1_list
#print axioms OpenFam.f152_1
#print axioms OpenFam.f152_2_list
#print axioms OpenFam.f152_2
