/-
  hodge/Xi12.lean — T41 (G479c-t): Aoki's exceptional element ξ_12, represented by (1, 8, 9)_12 (arXiv 2609.27301,
  Table 2), as a character: it is balanced (Hodge) for m = 12 and indecomposable (no splitting into two balanced
  parts), and its pullbacks to m = 36 and m = 72 (multiplication by 3 and 6) are balanced. Length 3 ≤ 6: algebraic by
  the cited node KANG (Prop 4.3 of 2609.27301 with Kang's theorem for Fermat fourfolds).

  Lean 4 core plus hodge/Indecomp, rfl.
-/
import hodge.Indecomp

namespace Xi12
open Indecomp

theorem xi12_bal : bal 12 [1, 8, 9] = true := rfl
theorem xi12_indec : indec 12 [1, 8, 9] = true := rfl
theorem xi12_lift36 : bal 36 [3, 24, 27] = true := rfl
theorem xi12_lift72 : bal 72 [6, 48, 54] = true := rfl

end Xi12

#print axioms Xi12.xi12_bal
#print axioms Xi12.xi12_indec
#print axioms Xi12.xi12_lift36
#print axioms Xi12.xi12_lift72
