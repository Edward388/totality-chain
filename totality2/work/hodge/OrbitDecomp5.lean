/-
  hodge/OrbitDecomp5.lean — T41 cycle 267: Galois orbit decomposition of the full unreached set at m = 96.

  Lean 4 core plus hodge/OrbitDecomp (union), hodge/Indecomp (indec), rfl (Kamiak). The twist orbits of the 34
  representatives give the 400 unreached characters of length 6 at m = 96 (a2_reach96, all_96.jsonl); 392 of them have
  no balanced splitting (the other 8: Unreached96.red96).
-/
import hodge.OrbitDecomp

namespace OrbitDecomp5
open Orbits Indecomp OrbitDecomp

def reps96 : List (List Nat) := [[1,  6,  15,  79,  93,  94],  [1,  14,  49,  66,  68,  90],  [1,  15,  34,  66,  79,  93],  [1,  15,  51,  62,  65,  94],  [1,  15,  51,  65,  66,  90],  [1,  17,  49,  65,  66,  90],  [1,  25,  49,  52,  73,  88],  [1,  25,  49,  64,  73,  76],  [1,  25,  49,  68,  72,  73],  [1,  33,  34,  49,  81,  90],  [1,  34,  36,  49,  78,  90],  [1,  34,  45,  49,  66,  93],  [1,  34,  49,  54,  66,  84],  [1,  34,  49,  54,  72,  78],  [2,  12,  14,  78,  90,  92],  [2,  14,  27,  75,  78,  92],  [2,  14,  33,  68,  81,  90],  [2,  14,  36,  68,  78,  90],  [2,  26,  50,  56,  74,  80],  [2,  27,  34,  72,  75,  78],  [2,  28,  34,  54,  78,  92],  [2,  32,  34,  54,  78,  88],  [2,  32,  38,  50,  80,  86],  [2,  33,  34,  45,  81,  93],  [2,  33,  34,  54,  81,  84],  [2,  34,  36,  45,  78,  93],  [2,  34,  36,  50,  82,  84],  [2,  34,  36,  54,  78,  84],  [2,  34,  39,  54,  72,  87],  [2,  34,  44,  54,  76,  78],  [2,  34,  48,  54,  72,  78],  [3,  27,  51,  60,  72,  75],  [4,  18,  42,  66,  68,  90],  [6,  30,  32,  54,  78,  88]]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size96 : Nat.beq (union 96 reps96).length 400 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr96 : Nat.beq ((union 96 reps96).filter (indec 96)).length 392 = true := rfl

end OrbitDecomp5

#print axioms OrbitDecomp5.size96
#print axioms OrbitDecomp5.irr96
