/-
  hodge/FamOne15.lean — T41 cycle 1934 (goal G865b): for p ≡ 1 (mod 14) the FamBal datum has x₀ = 1, the
  special element is 7p and F_p = {7p} ⊔ F′_p. For p = 15 (m = 14p = 210): F′_15 is balanced and
  indecomposable, by rfl (2^14 splittings). (p = 29, 43: computation tools/g865.py, meet in the middle.)
  Lean 4 core plus hodge/FamBal; no axioms.
-/
import hodge.FamBal

namespace FamOne15
open Indecomp FamBal

def f15' : List Nat := [197, 183, 169, 155, 141, 127, 113, 99, 85, 71, 57, 43, 29, 1]

theorem fam15_eq : fam 15 1 = [197, 183, 169, 155, 141, 127, 113, 99, 85, 71, 57, 43, 29, 105, 1] := rfl
theorem f15_bal : bal 210 f15' = true := rfl
set_option maxRecDepth 100000 in
theorem f15_indec : indec 210 f15' = true := rfl

end FamOne15

#print axioms FamOne15.fam15_eq
#print axioms FamOne15.f15_bal
#print axioms FamOne15.f15_indec
