/-
  hodge/APDoubleSmall2.lean — T41 cycle 321 (goal G56): the small sizes of the d = 6 and d = 8 APDouble families
  (a = 1), by rfl; with APDoubleIrr (d = 6: q ≥ 13; d = 8: q ≥ 16) the classification is complete:
    d = 6, m = 6q: [1 + kq (k < 6), 6 + 3q, 6q − 12] is irreducible exactly for q ∈ {6, 9, 12} ∪ [13, ∞)  (q ≥ 3)
    d = 8, m = 8q: [1 + kq (k < 8), 8 + 4q, 8q − 16] is irreducible exactly for q ∈ {8, 10, …, 14} ∪ [16, ∞)  (q ≥ 3)
-/
import hodge.Indecomp

namespace APDoubleSmall2
open Indecomp

def f6 (q : Nat) : List Nat := [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 1 + 4 * q, 1 + 5 * q, 6 + 3 * q, 6 * q - 12]
def f8 (q : Nat) : List Nat := [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 1 + 4 * q, 1 + 5 * q, 1 + 6 * q, 1 + 7 * q, 8 + 4 * q, 8 * q - 16]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem d6_small : [6, 9, 12].all (fun q => indec (6 * q) (f6 q)) = true ∧
    [3, 4, 5, 7, 8, 10, 11].all (fun q => !(indec (6 * q) (f6 q))) = true := ⟨rfl, rfl⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem d8_small : [8, 10, 11, 12, 13, 14].all (fun q => indec (8 * q) (f8 q)) = true ∧
    [3, 4, 5, 6, 7, 9, 15].all (fun q => !(indec (8 * q) (f8 q))) = true := ⟨rfl, rfl⟩

end APDoubleSmall2

#print axioms APDoubleSmall2.d6_small
#print axioms APDoubleSmall2.d8_small
