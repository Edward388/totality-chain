/-
  hodge/APDoubleSmall3.lean — T41 cycle 322 (goal G57): the small sizes of the d = 7 APDouble family (a = 1, m = 7q,
  q even), by rfl; with APDoubleMore (q ≥ 26) the classification is complete: irreducible exactly for even
  q ∈ {8, 10, 12, 14, 18, 20, 22, 24} ∪ [26, ∞) (q = 4, 6, 16 split).
-/
import hodge.Indecomp

namespace APDoubleSmall3
open Indecomp

def f7 (q : Nat) : List Nat :=
  [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 1 + 4 * q, 1 + 5 * q, 1 + 6 * q, 7 + 7 * q / 2, 7 * q - 14]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem d7_small : [8, 10, 12, 14, 18, 20, 22, 24].all (fun q => indec (7 * q) (f7 q)) = true ∧
    [4, 6, 16].all (fun q => !(indec (7 * q) (f7 q))) = true := ⟨rfl, rfl⟩

end APDoubleSmall3

#print axioms APDoubleSmall3.d7_small
