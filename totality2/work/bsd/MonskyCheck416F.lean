/-
  bsd/MonskyCheck416F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 83001 ≤ n ≤ 83200, the lists of
  bsd/MonskyCheck416, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero416F   s₂(n) = 0 for every n in zeroList
    sel_pos416F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck416F
open MonskyCheck MonskyFast

def zeroList : List Nat := [83001, 83003, 83017, 83018, 83027, 83033, 83035, 83049, 83051, 83059, 83066, 83067, 83073, 83081, 83082, 83083, 83090, 83098, 83114, 83123, 83130, 83131, 83138, 83145, 83146, 83154, 83162, 83163, 83170, 83179, 83185, 83193, 83194, 83195]
def posList : List (Nat × Nat) := [(83002, 2), (83005, 1), (83009, 2), (83010, 2), (83011, 2), (83013, 1), (83014, 1), (83015, 1), (83019, 2), (83021, 3), (83022, 1), (83023, 1), (83026, 2), (83029, 1), (83031, 1), (83037, 1), (83038, 1), (83039, 1), (83041, 2), (83042, 2), (83045, 1), (83046, 1), (83047, 1), (83054, 1), (83057, 2), (83058, 2), (83062, 1), (83063, 1), (83065, 2), (83069, 1), (83071, 1), (83074, 2), (83077, 1), (83078, 1), (83085, 1), (83086, 1), (83087, 1), (83089, 2), (83091, 2), (83093, 1), (83094, 1), (83095, 1), (83099, 2), (83101, 1), (83102, 1), (83103, 1), (83105, 2), (83107, 2), (83109, 1), (83110, 1), (83111, 3), (83113, 2), (83117, 1), (83118, 1), (83119, 1), (83121, 2), (83122, 2), (83126, 3), (83129, 4), (83134, 1), (83135, 1), (83137, 2), (83139, 2), (83141, 1), (83143, 1), (83147, 2), (83149, 1), (83155, 2), (83157, 1), (83158, 1), (83159, 3), (83161, 2), (83165, 1), (83166, 1), (83171, 2), (83173, 1), (83174, 1), (83177, 2), (83181, 1), (83182, 1), (83183, 1), (83186, 2), (83189, 3), (83190, 3), (83191, 3), (83197, 1), (83198, 3), (83199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero416F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos416F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck416F

#print axioms MonskyCheck416F.sel_zero416F
#print axioms MonskyCheck416F.sel_pos416F
