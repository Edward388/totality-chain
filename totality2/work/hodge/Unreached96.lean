/-
  hodge/Unreached96.lean — T41 cycle 266 (goal G8, m = 96): the arithmetic-progression orbits and the reducible
  characters among the 400 unreached characters of length 6 at m = 96 (a2_reach96, work/data/ckpt/agent2_T41/reach/
  all_96.jsonl; 34 orbits, 392 irreducible).

  Lean 4 core plus hodge/Unreached80 (hasAP), hodge/OrbitDecomp (union), hodge/HalfSplit (rest), rfl.
    size96ap, irr96ap, ap96   7 orbits give 40 unreached characters at m = 96, all irreducible, each with an
                              arithmetic progression of step m/4 = 24
    red96_ok, red96_count     the 8 reducible unreached characters are 48 plus an irreducible balanced 5-list
    size104, irr104, ap104    m = 104 (all_104.jsonl): 24 unreached characters, 2 orbits, all irreducible, each with
                              an arithmetic progression of step 26
  The full set at m = 96 (400 characters, 34 orbits): hodge/OrbitDecomp5 (Kamiak).
-/
import hodge.Unreached80

namespace Unreached96
open Orbits Indecomp OrbitDecomp HalfSplit Unreached80

def apreps96 : List (List Nat) := [[1,  25,  49,  52,  73,  88],  [1,  25,  49,  64,  73,  76],  [1,  25,  49,  68,  72,  73],  [2,  26,  50,  56,  74,  80],  [3,  27,  51,  60,  72,  75],  [4,  18,  42,  66,  68,  90],  [6,  30,  32,  54,  78,  88]]

set_option maxRecDepth 400000 in
theorem size96ap : Nat.beq (union 96 apreps96).length 40 = true := rfl

set_option maxRecDepth 400000 in
theorem irr96ap : (union 96 apreps96).all (indec 96) = true := rfl

set_option maxRecDepth 400000 in
theorem ap96 : (union 96 apreps96).all (hasAP 96) = true := rfl

def red96 : List (List Nat) := [[2,  34,  48,  54,  72,  78],  [6,  10,  48,  72,  74,  78],  [6,  30,  48,  50,  72,  82],  [14,  24,  46,  48,  66,  90],  [18,  22,  24,  48,  86,  90],  [18,  24,  42,  48,  62,  94],  [24,  38,  42,  48,  66,  70],  [26,  30,  48,  54,  58,  72]]

set_option maxRecDepth 100000 in
theorem red96_ok : red96.all (fun c => c.any (fun a => Nat.beq a 48) && bal 96 (rest 96 c) && indec 96 (rest 96 c)
    && !(indec 96 c)) = true := rfl

theorem red96_count : red96.length = 8 := rfl

def reps104 : List (List Nat) := [[1,  27,  53,  56,  79,  96],  [2,  28,  54,  60,  80,  88]]

set_option maxRecDepth 400000 in
theorem size104 : Nat.beq (union 104 reps104).length 24 = true := rfl

set_option maxRecDepth 400000 in
theorem irr104 : (union 104 reps104).all (indec 104) = true := rfl

set_option maxRecDepth 400000 in
theorem ap104 : (union 104 reps104).all (hasAP 104) = true := rfl

end Unreached96

#print axioms Unreached96.size96ap
#print axioms Unreached96.irr96ap
#print axioms Unreached96.ap96
#print axioms Unreached96.red96_ok
#print axioms Unreached96.red96_count
#print axioms Unreached96.size104
#print axioms Unreached96.irr104
#print axioms Unreached96.ap104
