/-
  hodge/Len5Odd2.lean — T41 cycle 879 (goal G588): balanced length-5 characters without m/2 at m = 2·odd.
  Computation (m ≤ 70): indecomposable unit-orbits not explained by the proved rules (families up to twist,
  gluing, scaling, splits) occur only at m = 18 (2), 30 (23), 42 (33), 54 (5), 62 (1), 66 (5), 70 (1); for
  m = 2p with p prime ≠ 31 every indecomposable orbit is explained. The m = 62 orbit [1, 33, 35, 39, 47] is the
  5-list of Indecomp/Reduce62 and the m = 70 orbit is Seed70. Representatives at m = 18, 62, 70: balanced and
  indecomposable by rfl.

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Indecomp

namespace Len5Odd2
open Indecomp

set_option maxRecDepth 100000 in
theorem u18_0 : bal 18 [1, 1, 14, 14, 15] = true ∧ indec 18 [1, 1, 14, 14, 15] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem u18_1 : bal 18 [1, 6, 7, 15, 16] = true ∧ indec 18 [1, 6, 7, 15, 16] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem u62_2 : bal 62 [1, 33, 35, 39, 47] = true ∧ indec 62 [1, 33, 35, 39, 47] = true := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem u70_3 : bal 70 [1, 29, 43, 45, 57] = true ∧ indec 70 [1, 29, 43, 45, 57] = true := ⟨rfl, rfl⟩

end Len5Odd2

#print axioms Len5Odd2.u18_0
#print axioms Len5Odd2.u18_1
#print axioms Len5Odd2.u62_2
#print axioms Len5Odd2.u70_3
