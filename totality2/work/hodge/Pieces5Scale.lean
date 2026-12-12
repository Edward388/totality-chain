/-
  hodge/Pieces5Scale.lean — T41 cycle 780 (goal G491): 22 of the 26 length-5 pieces of Pieces5 are scalings of
  balanced length-5 characters of m/2 or m/3 (ScaleBal): both pieces at m = 140 come from m = 70, and at m = 144
  14 from m = 72 and 6 from m = 48; the 4 primitive ones (gcd 1) at m = 144 remain.

  Lean 4 core plus hodge/ScaleBal (scale_bal, scl), rfl for the small balances and the list identities.
-/
import hodge.ScaleBal

namespace Pieces5Scale
open Indecomp ScaleBal

theorem s140_0_eq : scl 2 [1, 9, 44, 53, 68] = [2, 18, 88, 106, 136] := rfl
set_option maxRecDepth 100000 in
theorem s140_0 : bal (2 * 70) (scl 2 [1, 9, 44, 53, 68]) = true :=
  scale_bal 2 70 (Nat.succ_pos 1) (Nat.succ_pos 69) [1, 9, 44, 53, 68] rfl
theorem s140_1_eq : scl 2 [1, 29, 43, 45, 57] = [2, 58, 86, 90, 114] := rfl
set_option maxRecDepth 100000 in
theorem s140_1 : bal (2 * 70) (scl 2 [1, 29, 43, 45, 57]) = true :=
  scale_bal 2 70 (Nat.succ_pos 1) (Nat.succ_pos 69) [1, 29, 43, 45, 57] rfl
theorem s144_2_eq : scl 2 [1, 11, 39, 59, 70] = [2, 22, 78, 118, 140] := rfl
set_option maxRecDepth 100000 in
theorem s144_2 : bal (2 * 72) (scl 2 [1, 11, 39, 59, 70]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [1, 11, 39, 59, 70] rfl
theorem s144_4_eq : scl 2 [1, 25, 39, 49, 66] = [2, 50, 78, 98, 132] := rfl
set_option maxRecDepth 100000 in
theorem s144_4 : bal (2 * 72) (scl 2 [1, 25, 39, 49, 66]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [1, 25, 39, 49, 66] rfl
theorem s144_5_eq : scl 2 [1, 25, 48, 49, 57] = [2, 50, 96, 98, 114] := rfl
set_option maxRecDepth 100000 in
theorem s144_5 : bal (2 * 72) (scl 2 [1, 25, 48, 49, 57]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [1, 25, 48, 49, 57] rfl
theorem s144_6_eq : scl 2 [1, 25, 49, 51, 54] = [2, 50, 98, 102, 108] := rfl
set_option maxRecDepth 100000 in
theorem s144_6 : bal (2 * 72) (scl 2 [1, 25, 49, 51, 54]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [1, 25, 49, 51, 54] rfl
theorem s144_7_eq : scl 2 [1, 26, 37, 50, 66] = [2, 52, 74, 100, 132] := rfl
set_option maxRecDepth 100000 in
theorem s144_7 : bal (2 * 72) (scl 2 [1, 26, 37, 50, 66]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [1, 26, 37, 50, 66] rfl
theorem s144_8_eq : scl 2 [1, 37, 38, 40, 64] = [2, 74, 76, 80, 128] := rfl
set_option maxRecDepth 100000 in
theorem s144_8 : bal (2 * 72) (scl 2 [1, 37, 38, 40, 64]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [1, 37, 38, 40, 64] rfl
theorem s144_9_eq : scl 2 [1, 37, 38, 48, 56] = [2, 74, 76, 96, 112] := rfl
set_option maxRecDepth 100000 in
theorem s144_9 : bal (2 * 72) (scl 2 [1, 37, 38, 48, 56]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [1, 37, 38, 48, 56] rfl
theorem s144_11_eq : scl 3 [1, 16, 25, 38, 40] = [3, 48, 75, 114, 120] := rfl
set_option maxRecDepth 100000 in
theorem s144_11 : bal (3 * 48) (scl 3 [1, 16, 25, 38, 40]) = true :=
  scale_bal 3 48 (Nat.succ_pos 2) (Nat.succ_pos 47) [1, 16, 25, 38, 40] rfl
theorem s144_12_eq : scl 3 [1, 17, 27, 36, 39] = [3, 51, 81, 108, 117] := rfl
set_option maxRecDepth 100000 in
theorem s144_12 : bal (3 * 48) (scl 3 [1, 17, 27, 36, 39]) = true :=
  scale_bal 3 48 (Nat.succ_pos 2) (Nat.succ_pos 47) [1, 17, 27, 36, 39] rfl
theorem s144_13_eq : scl 3 [1, 18, 25, 34, 42] = [3, 54, 75, 102, 126] := rfl
set_option maxRecDepth 100000 in
theorem s144_13 : bal (3 * 48) (scl 3 [1, 18, 25, 34, 42]) = true :=
  scale_bal 3 48 (Nat.succ_pos 2) (Nat.succ_pos 47) [1, 18, 25, 34, 42] rfl
theorem s144_14_eq : scl 3 [1, 25, 26, 28, 40] = [3, 75, 78, 84, 120] := rfl
set_option maxRecDepth 100000 in
theorem s144_14 : bal (3 * 48) (scl 3 [1, 25, 26, 28, 40]) = true :=
  scale_bal 3 48 (Nat.succ_pos 2) (Nat.succ_pos 47) [1, 25, 26, 28, 40] rfl
theorem s144_15_eq : scl 2 [2, 10, 42, 58, 68] = [4, 20, 84, 116, 136] := rfl
set_option maxRecDepth 100000 in
theorem s144_15 : bal (2 * 72) (scl 2 [2, 10, 42, 58, 68]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [2, 10, 42, 58, 68] rfl
theorem s144_16_eq : scl 2 [2, 10, 50, 54, 64] = [4, 20, 100, 108, 128] := rfl
set_option maxRecDepth 100000 in
theorem s144_16 : bal (2 * 72) (scl 2 [2, 10, 50, 54, 64]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [2, 10, 50, 54, 64] rfl
theorem s144_17_eq : scl 2 [2, 26, 33, 50, 69] = [4, 52, 66, 100, 138] := rfl
set_option maxRecDepth 100000 in
theorem s144_17 : bal (2 * 72) (scl 2 [2, 26, 33, 50, 69]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [2, 26, 33, 50, 69] rfl
theorem s144_18_eq : scl 2 [2, 26, 42, 50, 60] = [4, 52, 84, 100, 120] := rfl
set_option maxRecDepth 100000 in
theorem s144_18 : bal (2 * 72) (scl 2 [2, 26, 42, 50, 60]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [2, 26, 42, 50, 60] rfl
theorem s144_19_eq : scl 2 [2, 26, 48, 50, 54] = [4, 52, 96, 100, 108] := rfl
set_option maxRecDepth 100000 in
theorem s144_19 : bal (2 * 72) (scl 2 [2, 26, 48, 50, 54]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [2, 26, 48, 50, 54] rfl
theorem s144_20_eq : scl 2 [2, 28, 38, 52, 60] = [4, 56, 76, 104, 120] := rfl
set_option maxRecDepth 100000 in
theorem s144_20 : bal (2 * 72) (scl 2 [2, 28, 38, 52, 60]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [2, 28, 38, 52, 60] rfl
theorem s144_21_eq : scl 3 [2, 18, 21, 34, 45] = [6, 54, 63, 102, 135] := rfl
set_option maxRecDepth 100000 in
theorem s144_21 : bal (3 * 48) (scl 3 [2, 18, 21, 34, 45]) = true :=
  scale_bal 3 48 (Nat.succ_pos 2) (Nat.succ_pos 47) [2, 18, 21, 34, 45] rfl
theorem s144_22_eq : scl 2 [4, 28, 30, 52, 66] = [8, 56, 60, 104, 132] := rfl
set_option maxRecDepth 100000 in
theorem s144_22 : bal (2 * 72) (scl 2 [4, 28, 30, 52, 66]) = true :=
  scale_bal 2 72 (Nat.succ_pos 1) (Nat.succ_pos 71) [4, 28, 30, 52, 66] rfl
theorem s144_23_eq : scl 3 [3, 16, 27, 30, 44] = [9, 48, 81, 90, 132] := rfl
set_option maxRecDepth 100000 in
theorem s144_23 : bal (3 * 48) (scl 3 [3, 16, 27, 30, 44]) = true :=
  scale_bal 3 48 (Nat.succ_pos 2) (Nat.succ_pos 47) [3, 16, 27, 30, 44] rfl

end Pieces5Scale

#print axioms Pieces5Scale.s140_0_eq
#print axioms Pieces5Scale.s140_0
#print axioms Pieces5Scale.s140_1_eq
#print axioms Pieces5Scale.s140_1
#print axioms Pieces5Scale.s144_2_eq
#print axioms Pieces5Scale.s144_2
#print axioms Pieces5Scale.s144_4_eq
#print axioms Pieces5Scale.s144_4
#print axioms Pieces5Scale.s144_5_eq
#print axioms Pieces5Scale.s144_5
#print axioms Pieces5Scale.s144_6_eq
#print axioms Pieces5Scale.s144_6
#print axioms Pieces5Scale.s144_7_eq
#print axioms Pieces5Scale.s144_7
#print axioms Pieces5Scale.s144_8_eq
#print axioms Pieces5Scale.s144_8
#print axioms Pieces5Scale.s144_9_eq
#print axioms Pieces5Scale.s144_9
#print axioms Pieces5Scale.s144_11_eq
#print axioms Pieces5Scale.s144_11
#print axioms Pieces5Scale.s144_12_eq
#print axioms Pieces5Scale.s144_12
#print axioms Pieces5Scale.s144_13_eq
#print axioms Pieces5Scale.s144_13
#print axioms Pieces5Scale.s144_14_eq
#print axioms Pieces5Scale.s144_14
#print axioms Pieces5Scale.s144_15_eq
#print axioms Pieces5Scale.s144_15
#print axioms Pieces5Scale.s144_16_eq
#print axioms Pieces5Scale.s144_16
#print axioms Pieces5Scale.s144_17_eq
#print axioms Pieces5Scale.s144_17
#print axioms Pieces5Scale.s144_18_eq
#print axioms Pieces5Scale.s144_18
#print axioms Pieces5Scale.s144_19_eq
#print axioms Pieces5Scale.s144_19
#print axioms Pieces5Scale.s144_20_eq
#print axioms Pieces5Scale.s144_20
#print axioms Pieces5Scale.s144_21_eq
#print axioms Pieces5Scale.s144_21
#print axioms Pieces5Scale.s144_22_eq
#print axioms Pieces5Scale.s144_22
#print axioms Pieces5Scale.s144_23_eq
#print axioms Pieces5Scale.s144_23
