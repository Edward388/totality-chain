/-
  hodge/Open20.lean — T41 cycle 831 (goal G541): the first fourfold characters not explained by the proved rules
  (pairs, m/2, QFam / QFamHalf up to twist, gluing, scaling, splits; add-and-subtract with |T| ≤ 3). Computation:
  none for m ≤ 19 and m = 22; one unit-orbit at m = 20, two at m = 21, six at m = 24. Representatives: balanced
  and indecomposable by rfl. (Candidates for Aoki-type exceptional classes; their algebraicity is open here.)

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Indecomp

namespace Open20
open Indecomp

set_option maxRecDepth 100000 in
theorem o20_0 : bal 20 [1, 1, 6, 17, 17, 18] = true ∧ indec 20 [1, 1, 6, 17, 17, 18] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem o21_1 : bal 21 [1, 4, 9, 15, 16, 18] = true ∧ indec 21 [1, 4, 9, 15, 16, 18] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem o21_2 : bal 21 [1, 4, 10, 13, 16, 19] = true ∧ indec 21 [1, 4, 10, 13, 16, 19] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem o24_3 : bal 24 [1, 1, 10, 19, 19, 22] = true ∧ indec 24 [1, 1, 10, 19, 19, 22] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem o24_4 : bal 24 [1, 1, 13, 18, 19, 20] = true ∧ indec 24 [1, 1, 13, 18, 19, 20] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem o24_5 : bal 24 [1, 1, 14, 17, 17, 22] = true ∧ indec 24 [1, 1, 14, 17, 17, 22] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem o24_6 : bal 24 [1, 1, 14, 17, 19, 20] = true ∧ indec 24 [1, 1, 14, 17, 19, 20] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem o24_7 : bal 24 [1, 4, 6, 17, 22, 22] = true ∧ indec 24 [1, 4, 6, 17, 22, 22] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem o24_8 : bal 24 [1, 8, 9, 13, 20, 21] = true ∧ indec 24 [1, 8, 9, 13, 20, 21] = true := ⟨rfl, rfl⟩

end Open20

#print axioms Open20.o20_0
#print axioms Open20.o21_1
#print axioms Open20.o21_2
#print axioms Open20.o24_3
#print axioms Open20.o24_4
#print axioms Open20.o24_5
#print axioms Open20.o24_6
#print axioms Open20.o24_7
#print axioms Open20.o24_8
