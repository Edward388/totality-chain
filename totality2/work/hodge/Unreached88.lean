/-
  hodge/Unreached88.lean — T41 cycle 236: the unreached characters of length 6 at m = 88 and the reducible ones at
  m = 90 (a2_reach85: m = 85, 86, 87, 89 have none; work/data/ckpt/agent2_T41/reach/all_<m>.jsonl).

  Lean 4 core plus hodge/Unreached80 (hasAP), hodge/OrbitDecomp (union), hodge/HalfSplit (rest), rfl.
    size88, irr88, ap88   2 orbits of 10 give the 20 unreached characters at m = 88, all irreducible, each with an
                          arithmetic progression of step m/4 = 22 (start odd in one orbit, even in the other)
    red90                 the 6 reducible unreached characters at m = 90 are 45 plus an irreducible balanced 5-list
  The 480 unreached characters at m = 90 (23 orbits, 474 irreducible): hodge/OrbitDecomp4 (Kamiak).
-/
import hodge.Unreached80

namespace Unreached88
open Orbits Indecomp OrbitDecomp HalfSplit Unreached80

def reps88 : List (List Nat) := [[1,  23,  45,  48,  67,  80],  [2,  24,  46,  52,  68,  72]]

set_option maxRecDepth 400000 in
theorem size88 : Nat.beq (union 88 reps88).length 20 = true := rfl

set_option maxRecDepth 400000 in
theorem irr88 : (union 88 reps88).all (indec 88) = true := rfl

set_option maxRecDepth 400000 in
theorem ap88 : (union 88 reps88).all (hasAP 88) = true := rfl

def red90 : List (List Nat) := [[2,  38,  45,  55,  56,  74],  [4,  22,  45,  58,  65,  76],  [5,  28,  45,  46,  64,  82],  [8,  26,  44,  45,  62,  85],  [14,  25,  32,  45,  68,  86],  [16,  34,  35,  45,  52,  88]]

set_option maxRecDepth 100000 in
theorem red90_ok : red90.all (fun c => c.any (fun a => Nat.beq a 45) && bal 90 (rest 90 c) && indec 90 (rest 90 c)
    && !(indec 90 c)) = true := rfl

theorem red90_count : red90.length = 6 := rfl

end Unreached88

#print axioms Unreached88.size88
#print axioms Unreached88.irr88
#print axioms Unreached88.ap88
#print axioms Unreached88.red90_ok
#print axioms Unreached88.red90_count
