/-
  bsd/MonskyCheck146F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 29001 ≤ n ≤ 29200, the lists of
  bsd/MonskyCheck146, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero146F   s₂(n) = 0 for every n in zeroList
    sel_pos146F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck146F
open MonskyCheck MonskyFast

def zeroList : List Nat := [29002, 29003, 29011, 29019, 29027, 29035, 29042, 29049, 29051, 29059, 29066, 29067, 29073, 29082, 29083, 29089, 29090, 29098, 29099, 29114, 29123, 29131, 29139, 29145, 29146, 29147, 29170, 29171, 29177, 29179]
def posList : List (Nat × Nat) := [(29001, 2), (29005, 3), (29006, 1), (29009, 2), (29010, 2), (29013, 1), (29014, 1), (29015, 1), (29017, 2), (29018, 2), (29021, 1), (29022, 1), (29023, 1), (29026, 2), (29029, 1), (29030, 1), (29031, 1), (29033, 2), (29037, 1), (29038, 1), (29039, 3), (29041, 4), (29045, 1), (29046, 1), (29047, 3), (29053, 3), (29054, 1), (29055, 3), (29058, 2), (29062, 3), (29063, 1), (29065, 2), (29069, 1), (29071, 3), (29074, 2), (29077, 1), (29078, 3), (29081, 2), (29085, 1), (29086, 1), (29087, 1), (29091, 2), (29093, 1), (29094, 1), (29101, 1), (29102, 1), (29103, 1), (29105, 2), (29107, 2), (29109, 1), (29110, 1), (29111, 1), (29113, 2), (29117, 1), (29118, 1), (29119, 1), (29121, 2), (29122, 2), (29126, 1), (29127, 1), (29129, 2), (29130, 2), (29134, 3), (29135, 1), (29137, 2), (29138, 2), (29141, 1), (29143, 3), (29149, 1), (29153, 2), (29154, 2), (29157, 1), (29158, 1), (29159, 1), (29162, 2), (29163, 2), (29165, 1), (29166, 1), (29167, 1), (29173, 1), (29174, 1), (29181, 1), (29182, 1), (29183, 1), (29185, 2), (29186, 2), (29190, 1), (29191, 1), (29193, 2), (29194, 2), (29195, 2), (29197, 1), (29198, 1), (29199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero146F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos146F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck146F

#print axioms MonskyCheck146F.sel_zero146F
#print axioms MonskyCheck146F.sel_pos146F
