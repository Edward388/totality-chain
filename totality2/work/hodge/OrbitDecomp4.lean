/-
  hodge/OrbitDecomp4.lean — T41 cycle 236: Galois orbit decomposition of the full unreached set at m = 90.

  Lean 4 core plus hodge/OrbitDecomp (union), hodge/Indecomp (indec), rfl (Kamiak). The twist orbits of the 23
  representatives give the 480 unreached characters of length 6 at m = 90 (a2_reach85, all_90.jsonl); 474 of them have
  no balanced splitting (the other 6: Unreached88.red90).
-/
import hodge.OrbitDecomp

namespace OrbitDecomp4
open Orbits Indecomp OrbitDecomp

def reps90 : List (List Nat) := [[1,  6,  14,  74,  87,  88],  [1,  7,  48,  52,  74,  88],  [1,  8,  26,  62,  85,  88],  [1,  12,  14,  74,  81,  88],  [1,  14,  24,  69,  74,  88],  [1,  14,  32,  62,  74,  87],  [1,  14,  37,  48,  82,  88],  [1,  14,  48,  58,  61,  88],  [1,  14,  48,  61,  62,  84],  [1,  14,  51,  61,  62,  81],  [1,  14,  57,  61,  62,  75],  [1,  14,  60,  61,  62,  72],  [1,  14,  61,  62,  63,  69],  [1,  16,  46,  61,  62,  84],  [1,  19,  37,  60,  73,  80],  [1,  19,  37,  65,  73,  75],  [1,  23,  38,  55,  74,  79],  [1,  32,  42,  46,  62,  87],  [1,  32,  46,  51,  62,  78],  [1,  32,  46,  62,  63,  66],  [1,  38,  46,  55,  56,  74],  [2,  38,  40,  56,  60,  74],  [2,  38,  45,  55,  56,  74]]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size90 : Nat.beq (union 90 reps90).length 480 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr90 : Nat.beq ((union 90 reps90).filter (indec 90)).length 474 = true := rfl

end OrbitDecomp4

#print axioms OrbitDecomp4.size90
#print axioms OrbitDecomp4.irr90
