/-
  hodge/Len6Scan.lean — T41 cycle 888 (goal G584): balanced indecomposable length-6 characters, m = 25–30.
  Computation (all multisets, all splits): number of indecomposable unit-orbits not explained by the proved rules
  (families up to twist, gluing, scaling, splits): m = 25: 0 (1 orbit, explained), 26: 0, 27: 0, 29: none at all,
  28: 3, 30: 29. Representatives of the three m = 28 orbits and one m = 30 orbit: balanced and indecomposable (rfl).

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Indecomp

namespace Len6Scan
open Indecomp

set_option maxRecDepth 100000 in
theorem u28_0 : bal 28 [1, 5, 6, 21, 25, 26] = true ∧ indec 28 [1, 5, 6, 21, 25, 26] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem u28_1 : bal 28 [1, 5, 8, 21, 24, 25] = true ∧ indec 28 [1, 5, 8, 21, 24, 25] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem u28_2 : bal 28 [1, 9, 11, 15, 23, 25] = true ∧ indec 28 [1, 9, 11, 15, 23, 25] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem u30_3 : bal 30 [1, 1, 8, 25, 27, 28] = true ∧ indec 30 [1, 1, 8, 25, 27, 28] = true := ⟨rfl, rfl⟩

end Len6Scan

#print axioms Len6Scan.u28_0
#print axioms Len6Scan.u28_1
#print axioms Len6Scan.u28_2
#print axioms Len6Scan.u30_3
