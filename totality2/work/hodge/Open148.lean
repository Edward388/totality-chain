/-
  hodge/Open148.lean — T41 goal G153: after the odd-length rule (c = {m/2} ⊔ B, B balanced; HalfIff), the length-6
  Hodge characters not reached by the inductive method at m = 148 form one unit orbit (36 characters) and at
  m = 152 two orbits (36 characters), all indecomposable (Kamiak a2_rodd 31945365, 8 shards per m; at m = 140, 144
  the reducible unreached orbits vanish: 108 = 6 orbits, 776 = 50 orbits, none reducible). Orbit representatives:
  balanced and indecomposable, by rfl.

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Indecomp

namespace Open148
open Indecomp

set_option maxRecDepth 100000 in
theorem rep148_0 : bal 148 [1, 38, 75, 78, 112, 140] = true ∧ indec 148 [1, 38, 75, 78, 112, 140] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep152_0 : bal 152 [1, 39, 77, 80, 115, 144] = true ∧ indec 152 [1, 39, 77, 80, 115, 144] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep152_1 : bal 152 [2, 40, 78, 84, 116, 136] = true ∧ indec 152 [2, 40, 78, 84, 116, 136] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep140_0 : bal 140 [1, 36, 71, 74, 106, 132] = true ∧ indec 140 [1, 36, 71, 74, 106, 132] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep140_1 : bal 140 [1, 58, 71, 86, 90, 114] = true ∧ indec 140 [1, 58, 71, 86, 90, 114] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep140_2 : bal 140 [2, 12, 86, 90, 114, 116] = true ∧ indec 140 [2, 12, 86, 90, 114, 116] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep140_3 : bal 140 [2, 40, 48, 84, 122, 124] = true ∧ indec 140 [2, 40, 48, 84, 122, 124] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep140_4 : bal 140 [2, 40, 58, 86, 114, 120] = true ∧ indec 140 [2, 40, 58, 86, 114, 120] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rep140_5 : bal 140 [2, 45, 58, 86, 114, 115] = true ∧ indec 140 [2, 45, 58, 86, 114, 115] = true := ⟨rfl, rfl⟩

end Open148

#print axioms Open148.rep148_0
#print axioms Open148.rep152_0
#print axioms Open148.rep152_1
#print axioms Open148.rep140_0
#print axioms Open148.rep140_1
#print axioms Open148.rep140_2
#print axioms Open148.rep140_3
#print axioms Open148.rep140_4
#print axioms Open148.rep140_5
