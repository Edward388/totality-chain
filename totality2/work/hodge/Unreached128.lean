/-
  hodge/Unreached128.lean — T41 cycle 360 (goal G46, m = 128): the unreached characters of length 6 at m = 128
  (Kamiak a2_reach128, all_128.jsonl): 28 characters in 3 Galois orbits, all irreducible, and every one is in the
  first pair family AP(a) + (2q + 4a, 4q − 8a) with q = 32 and a = 1, 2, 4 — so by APPairGen, APPairIrrGen2 and
  TwistBal/TwistIndec the whole unreached set at m = 128 is explained by that family.
-/
import hodge.Unreached80

namespace Unreached128
open Orbits Indecomp OrbitDecomp Unreached80

def reps128 : List (List Nat) := [[1, 33, 65, 97, 68, 120], [2, 34, 66, 98, 72, 112], [4, 36, 68, 100, 80, 96]]

set_option maxRecDepth 400000 in
theorem size128 : Nat.beq (union 128 reps128).length 28 = true := rfl

set_option maxRecDepth 400000 in
theorem irr128 : (union 128 reps128).all (indec 128) = true := rfl

set_option maxRecDepth 400000 in
theorem ap128 : (union 128 reps128).all (hasAP 128) = true := rfl

/-- the representatives are the first pair family [a, a+q, a+2q, a+3q, 2q+4a, 4q−8a], q = 32, a = 1, 2, 4 -/
theorem fam128 : reps128 = [1, 2, 4].map (fun a => [a, a + 32, a + 64, a + 96, 64 + 4 * a, 128 - 8 * a]) := rfl

end Unreached128

#print axioms Unreached128.size128
#print axioms Unreached128.irr128
#print axioms Unreached128.ap128
#print axioms Unreached128.fam128
