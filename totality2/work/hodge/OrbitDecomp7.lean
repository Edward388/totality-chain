/-
  hodge/OrbitDecomp7.lean — T41 cycle 368: Galois orbit decomposition of the full unreached set at m = 132.

  Lean 4 core plus hodge/OrbitDecomp (union), hodge/Indecomp (indec), rfl (Kamiak). The twist orbits of the 55
  representatives give the 1058 unreached characters of length 6 at m = 132 (all_132.jsonl); all are irreducible.
-/
import hodge.OrbitDecomp

namespace OrbitDecomp7
open Orbits Indecomp OrbitDecomp

def reps132 : List (List Nat) := [[1,  6,  21,  109,  129,  130],  [1,  16,  67,  88,  100,  124],  [1,  20,  67,  90,  92,  126],  [1,  21,  46,  90,  109,  129],  [1,  21,  69,  86,  89,  130],  [1,  21,  69,  89,  90,  126],  [1,  23,  67,  89,  90,  126],  [1,  25,  67,  88,  91,  124],  [1,  33,  50,  67,  121,  124],  [1,  33,  67,  74,  100,  121],  [1,  34,  67,  70,  100,  124],  [1,  44,  50,  67,  110,  124],  [1,  44,  67,  74,  100,  110],  [1,  45,  46,  67,  111,  126],  [1,  46,  48,  67,  108,  126],  [1,  46,  63,  67,  90,  129],  [1,  46,  67,  72,  90,  120],  [1,  50,  67,  74,  88,  116],  [2,  10,  54,  76,  126,  128],  [2,  10,  72,  76,  108,  128],  [2,  10,  90,  92,  100,  102],  [2,  12,  20,  108,  126,  128],  [2,  16,  33,  100,  121,  124],  [2,  16,  44,  100,  110,  124],  [2,  16,  46,  104,  108,  120],  [2,  18,  46,  102,  108,  120],  [2,  18,  68,  92,  96,  120],  [2,  20,  27,  93,  126,  128],  [2,  20,  36,  102,  108,  128],  [2,  20,  45,  92,  111,  126],  [2,  20,  48,  92,  108,  126],  [2,  20,  54,  63,  128,  129],  [2,  20,  54,  72,  120,  128],  [2,  20,  63,  90,  92,  129],  [2,  20,  72,  84,  90,  128],  [2,  20,  72,  90,  92,  120],  [2,  24,  68,  90,  92,  120],  [2,  33,  50,  62,  121,  128],  [2,  36,  46,  74,  118,  120],  [2,  39,  68,  90,  92,  105],  [2,  40,  46,  72,  108,  128],  [2,  44,  50,  62,  110,  128],  [2,  45,  46,  63,  111,  129],  [2,  45,  46,  72,  111,  120],  [2,  45,  68,  78,  92,  111],  [2,  46,  48,  63,  108,  129],  [2,  46,  48,  68,  112,  120],  [2,  46,  48,  72,  108,  120],  [2,  48,  60,  68,  92,  126],  [2,  48,  68,  78,  92,  108],  [2,  50,  62,  74,  98,  110],  [3,  36,  69,  78,  102,  108],  [3,  39,  68,  69,  105,  112],  [4,  16,  64,  88,  100,  124],  [4,  18,  60,  92,  96,  126]]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size132 : Nat.beq (union 132 reps132).length 1058 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr132 : (union 132 reps132).all (indec 132) = true := rfl

end OrbitDecomp7

#print axioms OrbitDecomp7.size132
#print axioms OrbitDecomp7.irr132
