/-
  hodge/Pairs4Split.lean — T41 cycle 1510 (goal G838): splitting the length-4 pair check by the first entry.
  quads m is the concatenation over the first entry x of x :: l (l ∈ triples m, head l ≥ x), so
    badQ_split   badQ m = flatten [badQAt m x | 1 ≤ x < m]
  and Pairs4.badQ m = [] follows from the pieces badQAt m x = [], each a smaller rfl (the single rfl for p = 67, 71
  ran out of memory at 64G on Kamiak).

  Lean 4 core plus hodge/Pairs4 (badQ), hodge/Pairs6Split (headGe, filter_flat_map).
-/
import hodge.Pairs4
import hodge.Pairs6Split

namespace Pairs4Split
open Indecomp Len3Class Len4Class Pairs6Small

def badQAt (m x : Nat) : List (List Nat) :=
  (((triples m).filter (Pairs6Split.headGe x)).map (fun l => x :: l)).filter (fun c => bal m c && !allPairs m 5 c)

theorem badQ_split (m : Nat) :
    Pairs4.badQ m = (((List.range m).filter (fun x => Nat.ble 1 x)).map (badQAt m)).flatten :=
  Pairs6Split.filter_flat_map _ _ _

theorem q7 : Pairs4.badQ 7 = [] := by
  rw [badQ_split]
  show badQAt 7 1 ++ (badQAt 7 2 ++ (badQAt 7 3 ++ (badQAt 7 4 ++ (badQAt 7 5 ++ (badQAt 7 6 ++ []))))) = []
  rfl

end Pairs4Split

#print axioms Pairs4Split.badQ_split
#print axioms Pairs4Split.q7
