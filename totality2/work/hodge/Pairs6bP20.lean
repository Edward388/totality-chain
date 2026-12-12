/-
  hodge/Pairs6bP20.lean — T41 goal G560 (Kamiak): piece x = 20 of the p = 23 length-6 pair check
  (Pairs6Split.badAt 23 20 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6bP20

set_option maxHeartbeats 0 in
set_option maxRecDepth 800000 in
theorem piece : Pairs6Split.badAt 23 20 = [] := rfl

end Pairs6bP20

#print axioms Pairs6bP20.piece
