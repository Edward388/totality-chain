/-
  hodge/APDoubleSmall.lean — T41 cycle 320 (goal G55): the small sizes of the d = 3 and d = 5 APDouble families (a = 1),
  by rfl, completing the classification with APDoubleIrr (d = 3, p ≥ 5) and APDoubleIrr5 (d = 5, p ≥ 9):
    d = 3, m = 6p:  [1, 1+2p, 1+4p, 3+3p, 6p−6] is irreducible exactly for p ≠ 2, 4 (p ≥ 2)
    d = 5, m = 10p: [1, 1+2p, …, 1+8p, 5+5p, 10p−10] is irreducible exactly for p ≠ 2, 3, 6 (p ≥ 2)
  (balanced for every p ≥ 2 by APDouble.)
-/
import hodge.Indecomp

namespace APDoubleSmall
open Indecomp

def f3 (p : Nat) : List Nat := [1, 1 + 2 * p, 1 + 4 * p, 3 + 3 * p, 6 * p - 6]
def f5 (p : Nat) : List Nat := [1, 1 + 2 * p, 1 + 4 * p, 1 + 6 * p, 1 + 8 * p, 5 + 5 * p, 10 * p - 10]

set_option maxRecDepth 100000 in
theorem d3_small : [3].all (fun p => indec (6 * p) (f3 p)) = true ∧
    [2, 4].all (fun p => !(indec (6 * p) (f3 p))) = true := ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem d5_small : [4, 5, 7, 8].all (fun p => indec (10 * p) (f5 p)) = true ∧
    [2, 3, 6].all (fun p => !(indec (10 * p) (f5 p))) = true := ⟨rfl, rfl⟩

end APDoubleSmall

#print axioms APDoubleSmall.d3_small
#print axioms APDoubleSmall.d5_small
