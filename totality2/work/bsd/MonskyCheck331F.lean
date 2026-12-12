/-
  bsd/MonskyCheck331F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 66001 ≤ n ≤ 66200, the lists of
  bsd/MonskyCheck331, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero331F   s₂(n) = 0 for every n in zeroList
    sel_pos331F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck331F
open MonskyCheck MonskyFast

def zeroList : List Nat := [66002, 66009, 66018, 66019, 66026, 66035, 66043, 66058, 66067, 66074, 66081, 66082, 66083, 66090, 66099, 66106, 66107, 66115, 66121, 66122, 66129, 66130, 66138, 66147, 66153, 66162, 66163, 66171, 66179, 66185]
def posList : List (Nat × Nat) := [(66001, 2), (66005, 1), (66007, 1), (66010, 2), (66011, 2), (66013, 1), (66014, 1), (66017, 2), (66021, 1), (66022, 3), (66023, 3), (66027, 2), (66029, 1), (66030, 1), (66031, 3), (66034, 2), (66037, 1), (66038, 1), (66039, 1), (66041, 2), (66045, 1), (66046, 1), (66047, 1), (66053, 1), (66054, 1), (66055, 1), (66057, 2), (66059, 2), (66061, 1), (66062, 1), (66065, 2), (66070, 1), (66071, 1), (66073, 2), (66077, 1), (66085, 1), (66086, 1), (66089, 2), (66091, 2), (66093, 1), (66094, 1), (66095, 1), (66097, 2), (66098, 2), (66102, 3), (66103, 1), (66109, 1), (66110, 1), (66111, 1), (66113, 4), (66117, 1), (66118, 1), (66119, 1), (66126, 1), (66127, 1), (66131, 2), (66133, 1), (66134, 3), (66135, 1), (66137, 2), (66142, 1), (66143, 1), (66145, 2), (66146, 2), (66149, 1), (66151, 1), (66154, 2), (66155, 2), (66157, 1), (66158, 1), (66161, 2), (66165, 1), (66166, 1), (66167, 3), (66169, 2), (66170, 2), (66173, 1), (66174, 1), (66178, 2), (66182, 1), (66183, 1), (66189, 1), (66190, 1), (66191, 1), (66193, 2), (66194, 2), (66197, 1), (66198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero331F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos331F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck331F

#print axioms MonskyCheck331F.sel_zero331F
#print axioms MonskyCheck331F.sel_pos331F
