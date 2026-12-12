/-
  hodge/Pairs6cP1.lean — T41 goal G697 (Kamiak): piece x = 1 of the p = 29 length-6 pair check
  (Pairs6Split.badAt 29 1 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6cP1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem piece : Pairs6Split.badAt 29 1 = [] := rfl

end Pairs6cP1

#print axioms Pairs6cP1.piece
