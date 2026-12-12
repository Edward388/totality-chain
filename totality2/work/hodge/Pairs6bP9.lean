/-
  hodge/Pairs6bP9.lean — T41 goal G560 (Kamiak): piece x = 9 of the p = 23 length-6 pair check
  (Pairs6Split.badAt 23 9 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6bP9

set_option maxHeartbeats 0 in
set_option maxRecDepth 800000 in
theorem piece : Pairs6Split.badAt 23 9 = [] := rfl

end Pairs6bP9

#print axioms Pairs6bP9.piece
