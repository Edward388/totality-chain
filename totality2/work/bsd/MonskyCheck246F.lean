/-
  bsd/MonskyCheck246F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 49001 ≤ n ≤ 49200, the lists of
  bsd/MonskyCheck246, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero246F   s₂(n) = 0 for every n in zeroList
    sel_pos246F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck246F
open MonskyCheck MonskyFast

def zeroList : List Nat := [49001, 49002, 49003, 49017, 49018, 49019, 49026, 49027, 49034, 49035, 49043, 49051, 49058, 49066, 49067, 49074, 49082, 49083, 49089, 49090, 49091, 49099, 49106, 49115, 49123, 49139, 49146, 49161, 49163, 49170, 49171, 49187]
def posList : List (Nat × Nat) := [(49006, 1), (49007, 3), (49009, 2), (49013, 1), (49015, 1), (49021, 3), (49022, 1), (49029, 1), (49030, 1), (49031, 1), (49033, 2), (49037, 1), (49038, 1), (49039, 1), (49042, 4), (49045, 1), (49046, 1), (49047, 1), (49053, 1), (49054, 1), (49055, 1), (49057, 2), (49061, 1), (49062, 1), (49063, 1), (49065, 2), (49069, 1), (49070, 1), (49071, 1), (49073, 2), (49078, 1), (49079, 1), (49081, 2), (49085, 1), (49087, 1), (49093, 1), (49094, 1), (49097, 2), (49101, 1), (49102, 1), (49103, 1), (49105, 2), (49107, 2), (49109, 1), (49110, 1), (49111, 1), (49114, 2), (49117, 1), (49118, 3), (49119, 1), (49121, 2), (49127, 1), (49129, 4), (49133, 1), (49134, 1), (49135, 3), (49137, 2), (49138, 2), (49141, 3), (49142, 1), (49143, 1), (49145, 2), (49151, 1), (49153, 2), (49154, 2), (49155, 2), (49157, 1), (49159, 1), (49162, 2), (49165, 1), (49166, 1), (49169, 2), (49173, 1), (49174, 1), (49177, 2), (49178, 2), (49181, 1), (49182, 1), (49183, 1), (49186, 2), (49189, 1), (49190, 1), (49191, 1), (49193, 2), (49195, 2), (49198, 3), (49199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero246F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos246F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck246F

#print axioms MonskyCheck246F.sel_zero246F
#print axioms MonskyCheck246F.sel_pos246F
