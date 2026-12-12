/-
  bsd/MonskyCheck311F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 62001 ≤ n ≤ 62200, the lists of
  bsd/MonskyCheck311, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero311F   s₂(n) = 0 for every n in zeroList
    sel_pos311F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck311F
open MonskyCheck MonskyFast

def zeroList : List Nat := [62002, 62003, 62009, 62011, 62018, 62026, 62027, 62043, 62049, 62067, 62074, 62097, 62098, 62099, 62106, 62113, 62114, 62115, 62121, 62122, 62131, 62138, 62147, 62153, 62161, 62170, 62171, 62178, 62187, 62193, 62195]
def posList : List (Nat × Nat) := [(62005, 3), (62006, 1), (62007, 1), (62013, 1), (62014, 1), (62015, 1), (62017, 2), (62021, 1), (62022, 1), (62029, 1), (62030, 1), (62031, 1), (62033, 2), (62035, 2), (62038, 1), (62039, 1), (62041, 2), (62042, 2), (62045, 3), (62047, 1), (62051, 2), (62053, 1), (62054, 1), (62057, 2), (62058, 2), (62059, 2), (62061, 1), (62062, 1), (62063, 1), (62065, 2), (62066, 2), (62069, 1), (62070, 1), (62071, 1), (62077, 1), (62078, 1), (62079, 1), (62081, 2), (62085, 1), (62086, 1), (62087, 1), (62089, 2), (62090, 2), (62093, 1), (62094, 1), (62095, 1), (62101, 3), (62102, 1), (62103, 1), (62105, 2), (62107, 2), (62110, 1), (62111, 1), (62117, 1), (62119, 1), (62123, 2), (62126, 1), (62129, 2), (62130, 2), (62133, 1), (62134, 1), (62137, 2), (62139, 2), (62141, 1), (62142, 1), (62143, 1), (62146, 4), (62149, 1), (62151, 1), (62155, 2), (62157, 1), (62158, 1), (62159, 1), (62162, 2), (62165, 1), (62166, 1), (62167, 1), (62169, 2), (62173, 1), (62174, 1), (62177, 2), (62179, 2), (62182, 1), (62183, 1), (62185, 2), (62186, 2), (62189, 1), (62191, 1), (62198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero311F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos311F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck311F

#print axioms MonskyCheck311F.sel_zero311F
#print axioms MonskyCheck311F.sel_pos311F
