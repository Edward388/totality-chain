/-
  bsd/MonskyCheck281F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 56001 ≤ n ≤ 56200, the lists of
  bsd/MonskyCheck281, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero281F   s₂(n) = 0 for every n in zeroList
    sel_pos281F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck281F
open MonskyCheck MonskyFast

def zeroList : List Nat := [56001, 56003, 56010, 56011, 56017, 56018, 56026, 56027, 56035, 56042, 56051, 56058, 56067, 56073, 56089, 56099, 56107, 56123, 56131, 56138, 56139, 56145, 56146, 56147, 56170, 56171, 56177, 56179, 56193]
def posList : List (Nat × Nat) := [(56002, 2), (56005, 1), (56006, 1), (56009, 2), (56013, 1), (56014, 3), (56015, 1), (56019, 2), (56021, 1), (56022, 3), (56029, 1), (56030, 1), (56031, 1), (56033, 4), (56037, 1), (56038, 1), (56039, 1), (56041, 2), (56045, 1), (56046, 1), (56047, 1), (56049, 2), (56053, 1), (56054, 1), (56055, 1), (56057, 2), (56059, 2), (56062, 1), (56063, 3), (56065, 2), (56069, 1), (56071, 3), (56077, 1), (56078, 1), (56081, 2), (56082, 2), (56083, 2), (56085, 1), (56086, 1), (56087, 1), (56090, 2), (56091, 2), (56093, 1), (56094, 1), (56095, 1), (56098, 2), (56101, 1), (56102, 1), (56103, 1), (56109, 1), (56110, 1), (56111, 1), (56113, 2), (56114, 2), (56117, 1), (56118, 1), (56119, 3), (56121, 2), (56122, 2), (56126, 1), (56127, 1), (56130, 2), (56134, 3), (56135, 1), (56137, 2), (56141, 1), (56143, 3), (56149, 1), (56153, 4), (56155, 2), (56157, 1), (56158, 1), (56159, 3), (56161, 2), (56162, 2), (56163, 4), (56165, 1), (56166, 1), (56167, 1), (56173, 3), (56174, 1), (56181, 1), (56182, 1), (56183, 1), (56185, 2), (56186, 2), (56189, 1), (56190, 1), (56191, 1), (56194, 2), (56195, 2), (56197, 1), (56198, 1), (56199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero281F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos281F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck281F

#print axioms MonskyCheck281F.sel_zero281F
#print axioms MonskyCheck281F.sel_pos281F
