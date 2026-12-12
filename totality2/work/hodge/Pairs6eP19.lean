/-
  hodge/Pairs6eP19.lean — T41 goal G785 (Kamiak): piece x = 19 of the p = 37 length-6 pair check
  (Pairs6Split.badAt 37 19 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6eP19

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem piece : Pairs6Split.badAt 37 19 = [] := rfl

end Pairs6eP19

#print axioms Pairs6eP19.piece
