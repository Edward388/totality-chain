/-
  hodge/OrbitDecomp6.lean — T41 cycle 301: Galois orbit decomposition of the full unreached set at m = 120.

  Lean 4 core plus hodge/OrbitDecomp (union), hodge/Indecomp (indec), rfl (Kamiak). The twist orbits of the 50
  representatives give the 670 unreached characters of length 6 at m = 120 (all_120.jsonl); 646 of them have no
  balanced splitting (the other 24: Unreached120.red120).
-/
import hodge.OrbitDecomp

namespace OrbitDecomp6
open Orbits Indecomp OrbitDecomp

def reps120 : List (List Nat) := [[1,  6,  19,  99,  117,  118],  [1,  11,  26,  97,  107,  118],  [1,  19,  42,  82,  99,  117],  [1,  22,  49,  73,  97,  118],  [1,  24,  49,  73,  97,  116],  [1,  25,  49,  61,  109,  115],  [1,  27,  31,  77,  107,  117],  [1,  30,  49,  61,  109,  110],  [1,  30,  49,  73,  97,  110],  [1,  31,  61,  64,  91,  112],  [1,  31,  61,  68,  91,  108],  [1,  31,  61,  76,  91,  100],  [1,  31,  61,  84,  91,  92],  [1,  34,  49,  61,  106,  109],  [1,  34,  49,  73,  97,  106],  [1,  38,  41,  63,  99,  118],  [1,  40,  41,  63,  99,  116],  [1,  40,  49,  61,  100,  109],  [1,  40,  49,  73,  97,  100],  [1,  41,  42,  61,  101,  114],  [1,  41,  42,  63,  99,  114],  [1,  41,  48,  61,  101,  108],  [1,  41,  48,  63,  99,  108],  [1,  41,  54,  61,  101,  102],  [1,  41,  54,  63,  99,  102],  [1,  41,  58,  63,  98,  99],  [1,  41,  60,  63,  96,  99],  [1,  41,  61,  72,  84,  101],  [1,  41,  63,  72,  84,  99],  [1,  46,  49,  61,  94,  109],  [1,  48,  49,  61,  92,  109],  [1,  49,  50,  61,  90,  109],  [1,  49,  50,  73,  90,  97],  [1,  49,  55,  73,  85,  97],  [1,  49,  60,  73,  80,  97],  [2,  6,  64,  88,  98,  102],  [2,  14,  64,  82,  94,  104],  [2,  16,  18,  98,  112,  114],  [2,  21,  57,  81,  82,  117],  [2,  26,  32,  82,  106,  112],  [2,  27,  51,  82,  87,  111],  [2,  32,  50,  62,  104,  110],  [2,  34,  54,  62,  94,  114],  [3,  33,  52,  63,  93,  116],  [3,  33,  63,  64,  93,  104],  [3,  39,  40,  63,  99,  116],  [5,  6,  64,  78,  95,  112],  [6,  8,  30,  102,  104,  110],  [6,  8,  50,  90,  102,  104],  [8,  32,  50,  56,  104,  110]]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size120 : Nat.beq (union 120 reps120).length 670 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr120 : Nat.beq ((union 120 reps120).filter (indec 120)).length 646 = true := rfl

end OrbitDecomp6

#print axioms OrbitDecomp6.size120
#print axioms OrbitDecomp6.irr120
