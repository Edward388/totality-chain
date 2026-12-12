/-
  hodge/Seeds5.lean — T41 cycle 787 (goal G498): the seeds of the open part at m = 140, 144. Rerunning the
  explanation with all proved rules (pairs, m/2, Triple-gluing, QFam / QFamHalf up to twist, scaling, any split)
  leaves 5 of 6 orbits at m = 140 and 37 of 50 at m = 144 unexplained (148, 152: none). They reduce by
  Triple-gluing and scaling to length-5 balanced characters at m = 70, 72, 48; the distinct unit-orbits of those
  seeds are listed here, balanced (rfl) with their indecomposability flag (rfl).

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Indecomp

namespace Seeds5
open Indecomp

set_option maxRecDepth 100000 in
theorem seed48_0 : bal 48 [1, 16, 25, 38, 40] = true ∧ indec 48 [1, 16, 25, 38, 40] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed48_1 : bal 48 [1, 17, 27, 36, 39] = true ∧ indec 48 [1, 17, 27, 36, 39] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed48_2 : bal 48 [1, 18, 25, 34, 42] = true ∧ indec 48 [1, 18, 25, 34, 42] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed48_3 : bal 48 [1, 25, 26, 28, 40] = true ∧ indec 48 [1, 25, 26, 28, 40] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed48_4 : bal 48 [2, 18, 21, 34, 45] = true ∧ indec 48 [2, 18, 21, 34, 45] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed48_5 : bal 48 [3, 16, 27, 30, 44] = true ∧ indec 48 [3, 16, 27, 30, 44] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed70_6 : bal 70 [1, 9, 44, 53, 68] = true ∧ indec 70 [1, 9, 44, 53, 68] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed70_7 : bal 70 [1, 29, 43, 45, 57] = true ∧ indec 70 [1, 29, 43, 45, 57] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_8 : bal 72 [1, 11, 39, 59, 70] = true ∧ indec 72 [1, 11, 39, 59, 70] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_9 : bal 72 [1, 25, 39, 49, 66] = true ∧ indec 72 [1, 25, 39, 49, 66] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_10 : bal 72 [1, 25, 48, 49, 57] = true ∧ indec 72 [1, 25, 48, 49, 57] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_11 : bal 72 [1, 25, 49, 51, 54] = true ∧ indec 72 [1, 25, 49, 51, 54] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_12 : bal 72 [1, 26, 37, 50, 66] = true ∧ indec 72 [1, 26, 37, 50, 66] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_13 : bal 72 [1, 37, 38, 40, 64] = true ∧ indec 72 [1, 37, 38, 40, 64] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_14 : bal 72 [1, 37, 38, 48, 56] = true ∧ indec 72 [1, 37, 38, 48, 56] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_15 : bal 72 [2, 10, 42, 58, 68] = true ∧ indec 72 [2, 10, 42, 58, 68] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_16 : bal 72 [2, 10, 50, 54, 64] = true ∧ indec 72 [2, 10, 50, 54, 64] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_17 : bal 72 [2, 26, 33, 50, 69] = true ∧ indec 72 [2, 26, 33, 50, 69] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_18 : bal 72 [2, 26, 42, 50, 60] = true ∧ indec 72 [2, 26, 42, 50, 60] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_19 : bal 72 [2, 26, 48, 50, 54] = true ∧ indec 72 [2, 26, 48, 50, 54] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_20 : bal 72 [2, 28, 38, 52, 60] = true ∧ indec 72 [2, 28, 38, 52, 60] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem seed72_21 : bal 72 [4, 28, 30, 52, 66] = true ∧ indec 72 [4, 28, 30, 52, 66] = true := ⟨rfl, rfl⟩

end Seeds5

#print axioms Seeds5.seed48_0
#print axioms Seeds5.seed48_1
#print axioms Seeds5.seed48_2
#print axioms Seeds5.seed48_3
#print axioms Seeds5.seed48_4
#print axioms Seeds5.seed48_5
#print axioms Seeds5.seed70_6
#print axioms Seeds5.seed70_7
#print axioms Seeds5.seed72_8
#print axioms Seeds5.seed72_9
#print axioms Seeds5.seed72_10
#print axioms Seeds5.seed72_11
#print axioms Seeds5.seed72_12
#print axioms Seeds5.seed72_13
#print axioms Seeds5.seed72_14
#print axioms Seeds5.seed72_15
#print axioms Seeds5.seed72_16
#print axioms Seeds5.seed72_17
#print axioms Seeds5.seed72_18
#print axioms Seeds5.seed72_19
#print axioms Seeds5.seed72_20
#print axioms Seeds5.seed72_21
