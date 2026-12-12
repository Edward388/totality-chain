/-
  hodge/Open144.lean — T41 goal G479c (statement check for stmt/Hodge): the 50 unit-orbit representatives of the
  length-6 Hodge characters not reached by the inductive method at m = 144 (a2_rodd 31945365, orbits recomputed by
  a2_orb) are balanced and indecomposable, by rfl.

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Indecomp

namespace Open144
open Indecomp

set_option maxRecDepth 100000 in
theorem rep144_0 : bal 144 [1, 6, 23, 119, 141, 142] = true ∧ indec 144 [1, 6, 23, 119, 141, 142] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_1 : bal 144 [1, 22, 73, 98, 100, 138] = true ∧ indec 144 [1, 22, 73, 98, 100, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_2 : bal 144 [1, 23, 50, 98, 119, 141] = true ∧ indec 144 [1, 23, 50, 98, 119, 141] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_3 : bal 144 [1, 25, 73, 97, 98, 138] = true ∧ indec 144 [1, 25, 73, 97, 98, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_4 : bal 144 [1, 37, 73, 76, 109, 136] = true ∧ indec 144 [1, 37, 73, 76, 109, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_5 : bal 144 [1, 50, 52, 73, 118, 138] = true ∧ indec 144 [1, 50, 52, 73, 118, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_6 : bal 144 [1, 50, 69, 73, 98, 141] = true ∧ indec 144 [1, 50, 69, 73, 98, 141] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_7 : bal 144 [1, 50, 73, 78, 98, 132] = true ∧ indec 144 [1, 50, 73, 78, 98, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_8 : bal 144 [1, 50, 73, 96, 98, 114] = true ∧ indec 144 [1, 50, 73, 96, 98, 114] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_9 : bal 144 [1, 50, 73, 98, 102, 108] = true ∧ indec 144 [1, 50, 73, 98, 102, 108] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_10 : bal 144 [2, 12, 22, 118, 138, 140] = true ∧ indec 144 [2, 12, 22, 118, 138, 140] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_11 : bal 144 [2, 20, 50, 114, 118, 128] = true ∧ indec 144 [2, 20, 50, 114, 118, 128] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_12 : bal 144 [2, 20, 74, 100, 104, 132] = true ∧ indec 144 [2, 20, 74, 100, 104, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_13 : bal 144 [2, 20, 74, 100, 108, 128] = true ∧ indec 144 [2, 20, 74, 100, 108, 128] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_14 : bal 144 [2, 20, 74, 108, 112, 116] = true ∧ indec 144 [2, 20, 74, 108, 112, 116] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_15 : bal 144 [2, 22, 36, 114, 118, 140] = true ∧ indec 144 [2, 22, 36, 114, 118, 140] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_16 : bal 144 [2, 22, 39, 111, 118, 140] = true ∧ indec 144 [2, 22, 39, 111, 118, 140] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_17 : bal 144 [2, 22, 48, 102, 118, 140] = true ∧ indec 144 [2, 22, 48, 102, 118, 140] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_18 : bal 144 [2, 22, 52, 100, 118, 138] = true ∧ indec 144 [2, 22, 52, 100, 118, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_19 : bal 144 [2, 26, 74, 98, 100, 132] = true ∧ indec 144 [2, 26, 74, 98, 100, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_20 : bal 144 [2, 38, 74, 80, 110, 128] = true ∧ indec 144 [2, 38, 74, 80, 110, 128] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_21 : bal 144 [2, 38, 74, 96, 110, 112] = true ∧ indec 144 [2, 38, 74, 96, 110, 112] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_22 : bal 144 [2, 52, 56, 74, 116, 132] = true ∧ indec 144 [2, 52, 56, 74, 116, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_23 : bal 144 [2, 52, 66, 74, 100, 138] = true ∧ indec 144 [2, 52, 66, 74, 100, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_24 : bal 144 [2, 52, 74, 80, 108, 116] = true ∧ indec 144 [2, 52, 74, 80, 108, 116] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_25 : bal 144 [2, 52, 74, 84, 100, 120] = true ∧ indec 144 [2, 52, 74, 84, 100, 120] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_26 : bal 144 [2, 52, 74, 96, 100, 108] = true ∧ indec 144 [2, 52, 74, 96, 100, 108] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_27 : bal 144 [3, 18, 21, 117, 135, 138] = true ∧ indec 144 [3, 18, 21, 117, 135, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_28 : bal 144 [3, 21, 54, 102, 117, 135] = true ∧ indec 144 [3, 21, 54, 102, 117, 135] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_29 : bal 144 [3, 32, 57, 75, 129, 136] = true ∧ indec 144 [3, 32, 57, 75, 129, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_30 : bal 144 [3, 39, 75, 84, 111, 120] = true ∧ indec 144 [3, 39, 75, 84, 111, 120] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_31 : bal 144 [3, 42, 51, 81, 117, 138] = true ∧ indec 144 [3, 42, 51, 81, 117, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_32 : bal 144 [3, 48, 51, 81, 117, 132] = true ∧ indec 144 [3, 48, 51, 81, 117, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_33 : bal 144 [3, 48, 57, 75, 120, 129] = true ∧ indec 144 [3, 48, 57, 75, 120, 129] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_34 : bal 144 [3, 51, 54, 75, 123, 126] = true ∧ indec 144 [3, 51, 54, 75, 123, 126] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_35 : bal 144 [3, 51, 54, 81, 117, 126] = true ∧ indec 144 [3, 51, 54, 81, 117, 126] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_36 : bal 144 [3, 51, 66, 81, 114, 117] = true ∧ indec 144 [3, 51, 66, 81, 114, 117] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_37 : bal 144 [4, 16, 52, 108, 116, 136] = true ∧ indec 144 [4, 16, 52, 108, 116, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_38 : bal 144 [4, 20, 24, 116, 132, 136] = true ∧ indec 144 [4, 20, 24, 116, 132, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_39 : bal 144 [4, 20, 42, 100, 128, 138] = true ∧ indec 144 [4, 20, 42, 100, 128, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_40 : bal 144 [4, 20, 42, 114, 116, 136] = true ∧ indec 144 [4, 20, 42, 114, 116, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_41 : bal 144 [4, 20, 48, 108, 116, 136] = true ∧ indec 144 [4, 20, 48, 108, 116, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_42 : bal 144 [4, 20, 48, 112, 116, 132] = true ∧ indec 144 [4, 20, 48, 112, 116, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_43 : bal 144 [4, 20, 54, 100, 126, 128] = true ∧ indec 144 [4, 20, 54, 100, 126, 128] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_44 : bal 144 [4, 20, 56, 104, 116, 132] = true ∧ indec 144 [4, 20, 56, 104, 116, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_45 : bal 144 [4, 20, 56, 108, 116, 128] = true ∧ indec 144 [4, 20, 56, 108, 116, 128] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_46 : bal 144 [4, 28, 76, 100, 104, 120] = true ∧ indec 144 [4, 28, 76, 100, 104, 120] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_47 : bal 144 [4, 56, 60, 76, 104, 132] = true ∧ indec 144 [4, 56, 60, 76, 104, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_48 : bal 144 [6, 27, 63, 99, 102, 135] = true ∧ indec 144 [6, 27, 63, 99, 102, 135] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep144_49 : bal 144 [9, 45, 48, 81, 117, 132] = true ∧ indec 144 [9, 45, 48, 81, 117, 132] = true := ⟨rfl, rfl⟩

end Open144

#print axioms Open144.rep144_0
#print axioms Open144.rep144_1
#print axioms Open144.rep144_2
#print axioms Open144.rep144_3
#print axioms Open144.rep144_4
#print axioms Open144.rep144_5
#print axioms Open144.rep144_6
#print axioms Open144.rep144_7
#print axioms Open144.rep144_8
#print axioms Open144.rep144_9
#print axioms Open144.rep144_10
#print axioms Open144.rep144_11
#print axioms Open144.rep144_12
#print axioms Open144.rep144_13
#print axioms Open144.rep144_14
#print axioms Open144.rep144_15
#print axioms Open144.rep144_16
#print axioms Open144.rep144_17
#print axioms Open144.rep144_18
#print axioms Open144.rep144_19
#print axioms Open144.rep144_20
#print axioms Open144.rep144_21
#print axioms Open144.rep144_22
#print axioms Open144.rep144_23
#print axioms Open144.rep144_24
#print axioms Open144.rep144_25
#print axioms Open144.rep144_26
#print axioms Open144.rep144_27
#print axioms Open144.rep144_28
#print axioms Open144.rep144_29
#print axioms Open144.rep144_30
#print axioms Open144.rep144_31
#print axioms Open144.rep144_32
#print axioms Open144.rep144_33
#print axioms Open144.rep144_34
#print axioms Open144.rep144_35
#print axioms Open144.rep144_36
#print axioms Open144.rep144_37
#print axioms Open144.rep144_38
#print axioms Open144.rep144_39
#print axioms Open144.rep144_40
#print axioms Open144.rep144_41
#print axioms Open144.rep144_42
#print axioms Open144.rep144_43
#print axioms Open144.rep144_44
#print axioms Open144.rep144_45
#print axioms Open144.rep144_46
#print axioms Open144.rep144_47
#print axioms Open144.rep144_48
#print axioms Open144.rep144_49
