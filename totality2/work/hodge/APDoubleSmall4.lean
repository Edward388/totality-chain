/-
  hodge/APDoubleSmall4.lean — T41 cycle 323 (goal G58, Kamiak): the small sizes of the d = 9 (m = 9q, q even) and
  d = 10 (m = 10q) APDouble families (a = 1), by rfl; with APDoubleMore (d = 9: q ≥ 34; d = 10: q ≥ 20):
    d = 9:  irreducible exactly for even q ∈ {6, 12, 16, 18, 22, 24, …, 32} ∪ [34, ∞)   (q = 4, 8, 10, 14, 20 split)
    d = 10: irreducible exactly for q ∈ {5, 8, 10, 13, …, 18} ∪ [20, ∞)                (q = 3, 4, 6, 7, 9, 11, 12, 19 split)
-/
import hodge.Indecomp

namespace APDoubleSmall4
open Indecomp

def f9 (q : Nat) : List Nat :=
  [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 1 + 4 * q, 1 + 5 * q, 1 + 6 * q, 1 + 7 * q, 1 + 8 * q, 9 + 9 * q / 2, 9 * q - 18]
def f10 (q : Nat) : List Nat :=
  [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 1 + 4 * q, 1 + 5 * q, 1 + 6 * q, 1 + 7 * q, 1 + 8 * q, 1 + 9 * q, 10 + 5 * q, 10 * q - 20]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem d9_small : [6, 12, 16, 18, 22, 24, 26, 28, 30, 32].all (fun q => indec (9 * q) (f9 q)) = true ∧
    [4, 8, 10, 14, 20].all (fun q => !(indec (9 * q) (f9 q))) = true := ⟨rfl, rfl⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem d10_small : [5, 8, 10, 13, 14, 15, 16, 17, 18].all (fun q => indec (10 * q) (f10 q)) = true ∧
    [3, 4, 6, 7, 9, 11, 12, 19].all (fun q => !(indec (10 * q) (f10 q))) = true := ⟨rfl, rfl⟩

end APDoubleSmall4

#print axioms APDoubleSmall4.d9_small
#print axioms APDoubleSmall4.d10_small
