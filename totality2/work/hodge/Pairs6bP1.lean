/-
  hodge/Pairs6bP1.lean — T41 goal G560 (Kamiak): piece x = 1 of the p = 23 length-6 pair check
  (Pairs6Split.badAt 23 1 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6bP1

set_option maxHeartbeats 0 in
set_option maxRecDepth 800000 in
theorem piece : Pairs6Split.badAt 23 1 = [] := rfl

end Pairs6bP1

#print axioms Pairs6bP1.piece
