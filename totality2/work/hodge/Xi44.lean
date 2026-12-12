/-
  hodge/Xi44.lean — T41 (G479c-t): Aoki's exceptional element ξ_44, represented by (8, 11, 15, 19, 27, 31, 43)_44
  (arXiv 2609.27301, Table 2; length 7 — the smallest open case X^6_44 of the Fermat Hodge conjecture). As a
  character it is balanced (Hodge) and indecomposable (no splitting into two balanced parts), so no block-wise
  reduction of length ≤ 6 exists; its pullback to m = 132 (×3) is balanced.

  Lean 4 core plus hodge/Indecomp, rfl.
-/
import hodge.Indecomp

namespace Xi44
open Indecomp

set_option maxRecDepth 100000 in
theorem xi44_bal : bal 44 [8, 11, 15, 19, 27, 31, 43] = true := rfl
set_option maxRecDepth 100000 in
theorem xi44_indec : indec 44 [8, 11, 15, 19, 27, 31, 43] = true := rfl
set_option maxRecDepth 100000 in
theorem xi44_lift132 : bal 132 [24, 33, 45, 57, 81, 93, 129] = true := rfl

end Xi44

#print axioms Xi44.xi44_bal
#print axioms Xi44.xi44_indec
#print axioms Xi44.xi44_lift132
