/-
  hodge/Pairs6eP31.lean — T41 goal G785 (Kamiak): piece x = 31 of the p = 37 length-6 pair check
  (Pairs6Split.badAt 37 31 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6eP31

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem piece : Pairs6Split.badAt 37 31 = [] := rfl

end Pairs6eP31

#print axioms Pairs6eP31.piece
