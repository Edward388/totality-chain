/-
  hodge/Pairs6cP11.lean — T41 goal G697 (Kamiak): piece x = 11 of the p = 29 length-6 pair check
  (Pairs6Split.badAt 29 11 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6cP11

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem piece : Pairs6Split.badAt 29 11 = [] := rfl

end Pairs6cP11

#print axioms Pairs6cP11.piece
