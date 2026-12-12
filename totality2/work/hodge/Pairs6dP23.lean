/-
  hodge/Pairs6dP23.lean — T41 goal G716 (Kamiak): piece x = 23 of the p = 31 length-6 pair check
  (Pairs6Split.badAt 31 23 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6dP23

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem piece : Pairs6Split.badAt 31 23 = [] := rfl

end Pairs6dP23

#print axioms Pairs6dP23.piece
