/-
  hodge/Pairs6eP29.lean — T41 goal G785 (Kamiak): piece x = 29 of the p = 37 length-6 pair check
  (Pairs6Split.badAt 37 29 = [], rfl).

  Lean 4 core plus hodge/Pairs6Split (badAt), rfl.
-/
import hodge.Pairs6Split

namespace Pairs6eP29

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem piece : Pairs6Split.badAt 37 29 = [] := rfl

end Pairs6eP29

#print axioms Pairs6eP29.piece
