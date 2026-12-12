/-
  bsd/MonskyCheck321F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 64001 ≤ n ≤ 64200, the lists of
  bsd/MonskyCheck321, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero321F   s₂(n) = 0 for every n in zeroList
    sel_pos321F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck321F
open MonskyCheck MonskyFast

def zeroList : List Nat := [64002, 64003, 64011, 64019, 64027, 64034, 64041, 64042, 64049, 64058, 64067, 64074, 64083, 64090, 64091, 64097, 64106, 64113, 64115, 64122, 64123, 64131, 64137, 64138, 64139, 64146, 64154, 64155, 64163, 64171, 64185, 64186, 64187, 64194, 64195]
def posList : List (Nat × Nat) := [(64001, 2), (64005, 1), (64006, 1), (64007, 1), (64010, 2), (64013, 1), (64014, 1), (64015, 1), (64018, 2), (64021, 3), (64022, 1), (64023, 1), (64029, 3), (64030, 1), (64031, 1), (64033, 2), (64037, 1), (64038, 1), (64039, 1), (64045, 3), (64046, 3), (64047, 1), (64054, 1), (64055, 1), (64057, 2), (64059, 2), (64063, 1), (64065, 2), (64066, 2), (64069, 1), (64070, 1), (64073, 2), (64077, 1), (64078, 3), (64079, 1), (64081, 2), (64085, 1), (64086, 1), (64087, 1), (64093, 1), (64094, 3), (64095, 1), (64099, 2), (64101, 1), (64102, 1), (64103, 1), (64105, 2), (64109, 1), (64110, 1), (64111, 1), (64114, 2), (64117, 3), (64118, 1), (64119, 1), (64121, 2), (64126, 1), (64127, 1), (64129, 2), (64133, 1), (64135, 1), (64142, 1), (64145, 2), (64147, 2), (64149, 1), (64151, 1), (64153, 2), (64157, 1), (64159, 1), (64162, 2), (64165, 1), (64166, 1), (64167, 3), (64169, 2), (64173, 1), (64174, 1), (64177, 2), (64178, 2), (64181, 3), (64182, 1), (64183, 1), (64189, 1), (64191, 1), (64193, 2), (64198, 1), (64199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero321F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos321F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck321F

#print axioms MonskyCheck321F.sel_zero321F
#print axioms MonskyCheck321F.sel_pos321F
