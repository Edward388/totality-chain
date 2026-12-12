/-
  hodge/Pairs6dP1.lean — T41 goal G716 (Kamiak): piece x = 1 of the p = 31 length-6 pair check
  (Pairs6Split.badAt 31 1 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6dP1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem piece : Pairs6Split.badAt 31 1 = [] := rfl

end Pairs6dP1

#print axioms Pairs6dP1.piece
