/-
  bsd/MonskyCheck351F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 70001 ≤ n ≤ 70200, the lists of
  bsd/MonskyCheck351, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero351F   s₂(n) = 0 for every n in zeroList
    sel_pos351F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck351F
open MonskyCheck MonskyFast

def zeroList : List Nat := [70003, 70017, 70018, 70019, 70033, 70035, 70041, 70042, 70043, 70051, 70058, 70066, 70067, 70082, 70089, 70090, 70091, 70099, 70105, 70106, 70107, 70113, 70114, 70122, 70123, 70129, 70130, 70138, 70139, 70154, 70163, 70169, 70179, 70186, 70194]
def posList : List (Nat × Nat) := [(70001, 2), (70005, 1), (70006, 1), (70007, 3), (70009, 2), (70010, 2), (70013, 3), (70014, 1), (70015, 1), (70022, 1), (70023, 1), (70026, 2), (70027, 2), (70030, 1), (70031, 1), (70037, 1), (70039, 1), (70045, 3), (70046, 1), (70049, 2), (70053, 1), (70054, 1), (70055, 1), (70057, 2), (70061, 1), (70062, 1), (70063, 1), (70069, 1), (70071, 1), (70073, 2), (70077, 1), (70078, 1), (70079, 1), (70081, 2), (70085, 1), (70086, 1), (70087, 1), (70093, 1), (70094, 1), (70095, 1), (70097, 2), (70098, 2), (70102, 1), (70103, 1), (70109, 1), (70111, 1), (70115, 2), (70117, 1), (70118, 1), (70121, 2), (70126, 3), (70127, 3), (70131, 4), (70133, 1), (70134, 3), (70141, 1), (70142, 1), (70143, 1), (70145, 2), (70147, 2), (70149, 1), (70151, 1), (70157, 1), (70158, 1), (70159, 3), (70161, 2), (70162, 2), (70165, 1), (70166, 1), (70167, 1), (70170, 2), (70171, 2), (70174, 1), (70177, 2), (70178, 2), (70181, 1), (70183, 1), (70185, 2), (70187, 2), (70189, 3), (70190, 1), (70193, 4), (70195, 2), (70197, 1), (70198, 1), (70199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero351F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos351F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck351F

#print axioms MonskyCheck351F.sel_zero351F
#print axioms MonskyCheck351F.sel_pos351F
