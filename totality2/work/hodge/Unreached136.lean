/-
  hodge/Unreached136.lean — T41 cycle 389 (goal G46, m = 136): the unreached characters of length 6 at m = 136
  (Kamiak a2_reach128, all_136.jsonl): 32 characters in 2 Galois orbits, all irreducible, and every one is in the
  first pair family AP(a) + (2q + 4a, 4q − 8a) with q = 34 and a = 1, 2.
-/
import hodge.Unreached80

namespace Unreached136
open Orbits Indecomp OrbitDecomp Unreached80

def reps136 : List (List Nat) := [[1, 35, 69, 103, 72, 128], [2, 36, 70, 104, 76, 120]]

set_option maxRecDepth 400000 in
theorem size136 : Nat.beq (union 136 reps136).length 32 = true := rfl

set_option maxRecDepth 400000 in
theorem irr136 : (union 136 reps136).all (indec 136) = true := rfl

set_option maxRecDepth 400000 in
theorem ap136 : (union 136 reps136).all (hasAP 136) = true := rfl

/-- the representatives are the first pair family [a, a+q, a+2q, a+3q, 2q+4a, 4q−8a], q = 34, a = 1, 2 -/
theorem fam136 : reps136 = [1, 2].map (fun a => [a, a + 34, a + 68, a + 102, 68 + 4 * a, 136 - 8 * a]) := rfl

end Unreached136

#print axioms Unreached136.size136
#print axioms Unreached136.irr136
#print axioms Unreached136.ap136
#print axioms Unreached136.fam136
