/-
  hodge/OrbitDecomp3.lean — T41 cycle 195: Galois orbit decomposition of the full unreached set at m = 84.

  Lean 4 core plus hodge/OrbitDecomp (union), hodge/Indecomp (indec), rfl (Kamiak). The twist orbits of the 25
  representatives give the 358 unreached characters of length 6 at m = 84 (a2_reach79, all_84.jsonl); 346 of them have
  no balanced splitting (the other 12: Unreached80.red84). Orbit sizes 4, 6×5, 12×11, 24×8.
-/
import hodge.OrbitDecomp

namespace OrbitDecomp3
open Orbits Indecomp OrbitDecomp

def reps84 : List (List Nat) := [[1, 6, 13, 69, 81, 82], [1, 12, 13, 69, 76, 81], [1, 13, 28, 51, 77, 82], [1, 13, 30, 58, 69, 81], [1, 13, 38, 50, 69, 81], [1, 13, 49, 51, 56, 82], [1, 25, 37, 43, 67, 79], [1, 25, 38, 43, 67, 78], [1, 26, 29, 45, 69, 82], [1, 28, 29, 51, 66, 77], [1, 29, 30, 43, 71, 78], [1, 29, 30, 45, 69, 78], [1, 29, 42, 45, 66, 69], [1, 29, 45, 48, 60, 69], [1, 30, 32, 43, 68, 78], [1, 30, 38, 43, 62, 78], [1, 32, 33, 43, 68, 75], [1, 33, 38, 43, 62, 75], [2, 4, 39, 50, 76, 81], [2, 15, 39, 57, 58, 81], [2, 15, 46, 57, 58, 74], [2, 15, 46, 57, 64, 68], [3, 8, 45, 52, 64, 80], [3, 15, 28, 51, 77, 78], [4, 20, 32, 54, 66, 76]]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size84 : Nat.beq (union 84 reps84).length 358 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr84 : Nat.beq ((union 84 reps84).filter (indec 84)).length 346 = true := rfl

end OrbitDecomp3

#print axioms OrbitDecomp3.size84
#print axioms OrbitDecomp3.irr84
