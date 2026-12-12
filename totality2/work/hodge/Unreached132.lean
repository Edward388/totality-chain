/-
  hodge/Unreached132.lean — T41 cycle 368 (goal G46, m = 132): the AP orbits among the 1058 unreached length-6
  characters at m = 132 (Kamiak a2_reach128, all_132.jsonl; 55 orbits, all irreducible, none reducible). The 30
  characters with an AP of step 33 form 2 orbits, and both representatives are the first pair family (q = 33, a = 1, 3).
  The full set: hodge/OrbitDecomp7 (Kamiak).
-/
import hodge.Unreached80

namespace Unreached132
open Orbits Indecomp OrbitDecomp Unreached80

def apreps132 : List (List Nat) := [[1, 34, 67, 100, 70, 124], [3, 36, 69, 102, 78, 108]]

set_option maxRecDepth 400000 in
theorem size132ap : Nat.beq (union 132 apreps132).length 30 = true := rfl

set_option maxRecDepth 400000 in
theorem irr132ap : (union 132 apreps132).all (indec 132) = true := rfl

set_option maxRecDepth 400000 in
theorem ap132 : (union 132 apreps132).all (hasAP 132) = true := rfl

theorem fam132 : apreps132 = [1, 3].map (fun a => [a, a + 33, a + 66, a + 99, 66 + 4 * a, 132 - 8 * a]) := rfl

end Unreached132

#print axioms Unreached132.size132ap
#print axioms Unreached132.irr132ap
#print axioms Unreached132.ap132
#print axioms Unreached132.fam132
