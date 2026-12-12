/-
  hodge/Pieces5.lean — T41 cycle 777 (goal G488): the length-5 pieces of the unreached orbits. For 3 of the 6
  orbits at m = 140 and 32 of the 50 at m = 144 the representative is Triple(a) glued (Glue) to a balanced length-5
  character R ⊔ [2a]; the distinct unit-orbits of these pieces are listed here with balance and indecomposability by
  rfl. They are odd-length balanced characters without m/2 at even m (not QFam / QFamHalf), the new input the reach
  search lacked; iterated Triple-gluing does not reduce them further (computation).

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Indecomp

namespace Pieces5
open Indecomp

set_option maxRecDepth 100000 in
theorem p140_0 : bal 140 [2, 18, 88, 106, 136] = true ∧ indec 140 [2, 18, 88, 106, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p140_1 : bal 140 [2, 58, 86, 90, 114] = true ∧ indec 140 [2, 58, 86, 90, 114] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_0 : bal 144 [1, 50, 73, 98, 138] = true ∧ indec 144 [1, 50, 73, 98, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_1 : bal 144 [1, 73, 74, 76, 136] = true ∧ indec 144 [1, 73, 74, 76, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_2 : bal 144 [2, 22, 78, 118, 140] = true ∧ indec 144 [2, 22, 78, 118, 140] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_3 : bal 144 [2, 50, 69, 98, 141] = true ∧ indec 144 [2, 50, 69, 98, 141] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_4 : bal 144 [2, 50, 78, 98, 132] = true ∧ indec 144 [2, 50, 78, 98, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_5 : bal 144 [2, 50, 96, 98, 114] = true ∧ indec 144 [2, 50, 96, 98, 114] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_6 : bal 144 [2, 50, 98, 102, 108] = true ∧ indec 144 [2, 50, 98, 102, 108] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_7 : bal 144 [2, 52, 74, 100, 132] = true ∧ indec 144 [2, 52, 74, 100, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_8 : bal 144 [2, 74, 76, 80, 128] = true ∧ indec 144 [2, 74, 76, 80, 128] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_9 : bal 144 [2, 74, 76, 96, 112] = true ∧ indec 144 [2, 74, 76, 96, 112] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_10 : bal 144 [3, 32, 75, 114, 136] = true ∧ indec 144 [3, 32, 75, 114, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_11 : bal 144 [3, 48, 75, 114, 120] = true ∧ indec 144 [3, 48, 75, 114, 120] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_12 : bal 144 [3, 51, 81, 108, 117] = true ∧ indec 144 [3, 51, 81, 108, 117] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_13 : bal 144 [3, 54, 75, 102, 126] = true ∧ indec 144 [3, 54, 75, 102, 126] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_14 : bal 144 [3, 75, 78, 84, 120] = true ∧ indec 144 [3, 75, 78, 84, 120] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_15 : bal 144 [4, 20, 84, 116, 136] = true ∧ indec 144 [4, 20, 84, 116, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_16 : bal 144 [4, 20, 100, 108, 128] = true ∧ indec 144 [4, 20, 100, 108, 128] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_17 : bal 144 [4, 52, 66, 100, 138] = true ∧ indec 144 [4, 52, 66, 100, 138] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_18 : bal 144 [4, 52, 84, 100, 120] = true ∧ indec 144 [4, 52, 84, 100, 120] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_19 : bal 144 [4, 52, 96, 100, 108] = true ∧ indec 144 [4, 52, 96, 100, 108] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_20 : bal 144 [4, 56, 76, 104, 120] = true ∧ indec 144 [4, 56, 76, 104, 120] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_21 : bal 144 [6, 54, 63, 102, 135] = true ∧ indec 144 [6, 54, 63, 102, 135] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_22 : bal 144 [8, 56, 60, 104, 132] = true ∧ indec 144 [8, 56, 60, 104, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem p144_23 : bal 144 [9, 48, 81, 90, 132] = true ∧ indec 144 [9, 48, 81, 90, 132] = true := ⟨rfl, rfl⟩

end Pieces5

#print axioms Pieces5.p140_0
#print axioms Pieces5.p140_1
#print axioms Pieces5.p144_0
#print axioms Pieces5.p144_1
#print axioms Pieces5.p144_2
#print axioms Pieces5.p144_3
#print axioms Pieces5.p144_4
#print axioms Pieces5.p144_5
#print axioms Pieces5.p144_6
#print axioms Pieces5.p144_7
#print axioms Pieces5.p144_8
#print axioms Pieces5.p144_9
#print axioms Pieces5.p144_10
#print axioms Pieces5.p144_11
#print axioms Pieces5.p144_12
#print axioms Pieces5.p144_13
#print axioms Pieces5.p144_14
#print axioms Pieces5.p144_15
#print axioms Pieces5.p144_16
#print axioms Pieces5.p144_17
#print axioms Pieces5.p144_18
#print axioms Pieces5.p144_19
#print axioms Pieces5.p144_20
#print axioms Pieces5.p144_21
#print axioms Pieces5.p144_22
#print axioms Pieces5.p144_23
