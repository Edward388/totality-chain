/-
  hodge/Unreached120.lean — T41 cycle 301 (goal G18, m = 120): the AP orbits and the reducible characters among the
  670 unreached length-6 characters at m = 120 (a2_reach112, all_120.jsonl; 50 orbits, 646 irreducible).

  Lean 4 core plus hodge/Unreached80 (hasAP), hodge/OrbitDecomp (union), hodge/HalfSplit (rest), rfl.
    size120ap, irr120ap, ap120   6 orbits give 44 unreached characters with an AP of step 30, all irreducible
                                 ([1, 31, 61, 91, 64, 112] is the first pair family, a = 1)
    red120_ok, red120_count      the 24 reducible ones are 60 plus an irreducible balanced 5-list
  The full set (670 characters, 50 orbits): hodge/OrbitDecomp6 (Kamiak).
-/
import hodge.Unreached80

namespace Unreached120
open Orbits Indecomp OrbitDecomp HalfSplit Unreached80

def apreps120 : List (List Nat) := [[1,  31,  61,  64,  91,  112],  [1,  31,  61,  68,  91,  108],  [1,  31,  61,  76,  91,  100],  [1,  31,  61,  84,  91,  92],  [3,  33,  52,  63,  93,  116],  [3,  33,  63,  64,  93,  104]]

set_option maxRecDepth 400000 in
theorem size120ap : Nat.beq (union 120 apreps120).length 44 = true := rfl

set_option maxRecDepth 400000 in
theorem irr120ap : (union 120 apreps120).all (indec 120) = true := rfl

set_option maxRecDepth 400000 in
theorem ap120 : (union 120 apreps120).all (hasAP 120) = true := rfl

def red120 : List (List Nat) := [[1,  41,  60,  63,  96,  99],  [1,  49,  60,  73,  80,  97],  [3,  17,  60,  72,  97,  111],  [3,  39,  60,  61,  96,  101],  [7,  31,  60,  79,  80,  103],  [7,  47,  60,  72,  81,  93],  [9,  11,  60,  91,  93,  96],  [9,  23,  48,  60,  103,  117],  [11,  40,  59,  60,  83,  107],  [13,  37,  60,  61,  80,  109],  [13,  48,  53,  60,  87,  99],  [17,  40,  41,  60,  89,  113],  [19,  24,  59,  60,  81,  117],  [19,  43,  60,  67,  80,  91],  [21,  24,  57,  60,  79,  119],  [21,  33,  60,  67,  72,  107],  [23,  40,  47,  60,  71,  119],  [24,  27,  29,  60,  109,  111],  [24,  49,  51,  60,  87,  89],  [27,  39,  48,  60,  73,  113],  [29,  40,  53,  60,  77,  101],  [31,  33,  60,  69,  71,  96],  [37,  51,  60,  63,  72,  77],  [43,  48,  57,  60,  69,  83]]

set_option maxRecDepth 100000 in
theorem red120_ok : red120.all (fun c => c.any (fun a => Nat.beq a 60) && bal 120 (rest 120 c) && indec 120 (rest 120 c)
    && !(indec 120 c)) = true := rfl

theorem red120_count : red120.length = 24 := rfl

end Unreached120

#print axioms Unreached120.size120ap
#print axioms Unreached120.irr120ap
#print axioms Unreached120.ap120
#print axioms Unreached120.red120_ok
#print axioms Unreached120.red120_count
