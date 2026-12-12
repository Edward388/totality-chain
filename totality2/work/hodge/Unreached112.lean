/-
  hodge/Unreached112.lean — T41 cycle 300 (goal G18): the unreached characters of length 6 at m = 112 (a2_reach112,
  work/data/ckpt/agent2_T41/reach/all_112.jsonl).

  Lean 4 core plus hodge/Unreached80 (hasAP), hodge/OrbitDecomp (union), hodge/Indecomp (indec), rfl.
    size112, irr112     8 Galois orbits give the 84 unreached characters, all irreducible
    ap112               3 of the orbits (24 characters) carry an AP of step 28; two are the first pair family
                        (a = 1: [1, 29, 57, 85, 60, 104]; a = 2: [2, 30, 58, 86, 64, 96]) — balanced and irreducible
                        for all sizes by APPairGen / APPairIrrGen2 / TwistIndec
-/
import hodge.Unreached80

namespace Unreached112
open Orbits Indecomp OrbitDecomp Unreached80

def reps112 : List (List Nat) := [[1,  29,  57,  60,  85,  104],  [2,  18,  58,  74,  84,  100],  [2,  20,  58,  72,  84,  100],  [2,  30,  58,  64,  86,  96],  [2,  30,  58,  72,  86,  88],  [2,  36,  42,  58,  98,  100],  [2,  36,  58,  68,  84,  88],  [4,  20,  42,  68,  98,  104]]
def apreps112 : List (List Nat) := [[1,  29,  57,  60,  85,  104],  [2,  30,  58,  64,  86,  96],  [2,  30,  58,  72,  86,  88]]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size112 : Nat.beq (union 112 reps112).length 84 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr112 : (union 112 reps112).all (indec 112) = true := rfl

set_option maxRecDepth 400000 in
theorem ap112 : Nat.beq (union 112 apreps112).length 24 = true && (union 112 apreps112).all (hasAP 112) = true := rfl

end Unreached112

#print axioms Unreached112.size112
#print axioms Unreached112.irr112
#print axioms Unreached112.ap112
