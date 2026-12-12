/-
  hodge/Unreached80.lean — T41 cycle 195: the unreached characters of length 6 at m = 80 and the reducible ones at
  m = 84 (a2_reach79: m = 79, 81, 82, 83 have none; work/data/ckpt/agent2_T41/reach/all_<m>.jsonl).

  Lean 4 core plus hodge/OrbitDecomp (union, orbit), hodge/HalfSplit (rest), hodge/Indecomp (bal, indec), rfl.
    size80, irr80   the twist orbits of 3 representatives give the 24 unreached characters at m = 80, all
                    without a balanced splitting
    ap80            each of the 24 contains an arithmetic progression a, a + 20, a + 40, a + 60 (step m/4) — the
                    pattern of m = 32 (O32) and m = 64: AP of step m/4 plus a pair
    red84           the 12 reducible unreached characters at m = 84 contain 42, the other five entries are balanced
                    and have no balanced splitting (as at m = 36 … 78, HalfSplit)
  The orbit decomposition of the 358 unreached characters at m = 84 (25 orbits, 346 irreducible) is
  hodge/OrbitDecomp3 (Kamiak).
-/
import hodge.OrbitDecomp
import hodge.HalfSplit

namespace Unreached80
open Orbits Indecomp OrbitDecomp HalfSplit

def reps80 : List (List Nat) := [[1, 21, 41, 44, 61, 72], [1, 21, 41, 48, 61, 68], [1, 21, 41, 52, 61, 64]]

set_option maxRecDepth 400000 in
theorem size80 : Nat.beq (union 80 reps80).length 24 = true := rfl

set_option maxRecDepth 400000 in
theorem irr80 : (union 80 reps80).all (indec 80) = true := rfl

def hasAP (m : Nat) (c : List Nat) : Bool :=
  c.any (fun a => [1, 2, 3].all (fun k => c.any (fun b => Nat.beq b ((a + k * (m / 4)) % m))))

set_option maxRecDepth 400000 in
theorem ap80 : (union 80 reps80).all (hasAP 80) = true := rfl

def red84 : List (List Nat) := [[1, 29, 42, 45, 66, 69], [3, 11, 42, 54, 67, 75], [3, 27, 42, 43, 66, 71], [5, 9, 42, 57, 61, 78], [6, 23, 27, 42, 75, 79], [6, 33, 37, 42, 65, 69], [9, 17, 30, 42, 73, 81], [13, 18, 41, 42, 57, 81], [15, 18, 39, 42, 55, 83], [15, 19, 42, 47, 51, 78], [25, 33, 42, 45, 53, 54], [30, 31, 39, 42, 51, 59]]

set_option maxRecDepth 100000 in
theorem red84_ok : red84.all (fun c => c.any (fun a => Nat.beq a 42) && bal 84 (rest 84 c) && indec 84 (rest 84 c)
    && !(indec 84 c)) = true := rfl

theorem red84_count : red84.length = 12 := rfl

end Unreached80

#print axioms Unreached80.size80
#print axioms Unreached80.irr80
#print axioms Unreached80.ap80
#print axioms Unreached80.red84_ok
#print axioms Unreached80.red84_count
