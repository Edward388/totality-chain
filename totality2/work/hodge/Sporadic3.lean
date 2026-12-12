/-
  hodge/Sporadic3.lean — T41 cycle 863 (goal G572): the sporadic balanced length-3 characters. Computation (m ≤ 60):
  every balanced [x, y, z] is a unit twist of Triple(a), or {m/2} ⊔ pair, or a scaling from a smaller m, except the
  unit orbits listed here, which occur only for m = 12, 14, 18, 20, 24, 30, 42, 60 (1, 1, 1, 1, 2, 4, 4, 2 orbits) —
  the exceptional degrees of Fermat curve characters (cf. Koblitz–Rohrlich, Aoki). Representatives balanced and
  indecomposable by rfl.

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Indecomp

namespace Sporadic3
open Indecomp

set_option maxRecDepth 100000 in
theorem s12_0 : bal 12 [1, 8, 9] = true ∧ indec 12 [1, 8, 9] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s14_1 : bal 14 [1, 9, 11] = true ∧ indec 14 [1, 9, 11] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s18_2 : bal 18 [1, 12, 14] = true ∧ indec 18 [1, 12, 14] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s20_3 : bal 20 [1, 12, 17] = true ∧ indec 20 [1, 12, 17] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s24_4 : bal 24 [1, 16, 19] = true ∧ indec 24 [1, 16, 19] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s24_5 : bal 24 [1, 17, 18] = true ∧ indec 24 [1, 17, 18] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s30_6 : bal 30 [1, 17, 27] = true ∧ indec 30 [1, 17, 27] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s30_7 : bal 30 [1, 19, 25] = true ∧ indec 30 [1, 19, 25] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s30_8 : bal 30 [1, 20, 24] = true ∧ indec 30 [1, 20, 24] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s30_9 : bal 30 [2, 21, 22] = true ∧ indec 30 [2, 21, 22] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s42_10 : bal 42 [1, 24, 38] = true ∧ indec 42 [1, 24, 38] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s42_11 : bal 42 [1, 25, 37] = true ∧ indec 42 [1, 25, 37] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s42_12 : bal 42 [1, 29, 33] = true ∧ indec 42 [1, 29, 33] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s42_13 : bal 42 [1, 30, 32] = true ∧ indec 42 [1, 30, 32] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s60_14 : bal 60 [1, 40, 49] = true ∧ indec 60 [1, 40, 49] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem s60_15 : bal 60 [1, 41, 48] = true ∧ indec 60 [1, 41, 48] = true := ⟨rfl, rfl⟩

end Sporadic3

#print axioms Sporadic3.s12_0
#print axioms Sporadic3.s14_1
#print axioms Sporadic3.s18_2
#print axioms Sporadic3.s20_3
#print axioms Sporadic3.s24_4
#print axioms Sporadic3.s24_5
#print axioms Sporadic3.s30_6
#print axioms Sporadic3.s30_7
#print axioms Sporadic3.s30_8
#print axioms Sporadic3.s30_9
#print axioms Sporadic3.s42_10
#print axioms Sporadic3.s42_11
#print axioms Sporadic3.s42_12
#print axioms Sporadic3.s42_13
#print axioms Sporadic3.s60_14
#print axioms Sporadic3.s60_15
