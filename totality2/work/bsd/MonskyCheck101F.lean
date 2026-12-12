/-
  bsd/MonskyCheck101F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 20001 ≤ n ≤ 20200, the lists of
  bsd/MonskyCheck101, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero101F   s₂(n) = 0 for every n in zeroList
    sel_pos101F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck101F
open MonskyCheck MonskyFast

def zeroList : List Nat := [20010, 20011, 20027, 20035, 20042, 20049, 20051, 20058, 20067, 20073, 20074, 20081, 20082, 20083, 20098, 20099, 20107, 20121, 20122, 20123, 20138, 20145, 20147, 20163, 20170, 20179, 20185, 20186, 20193, 20195]
def posList : List (Nat × Nat) := [(20001, 2), (20002, 4), (20003, 2), (20005, 3), (20006, 1), (20009, 2), (20013, 1), (20014, 1), (20015, 1), (20017, 2), (20018, 2), (20019, 2), (20021, 1), (20022, 3), (20023, 1), (20026, 2), (20029, 1), (20030, 1), (20031, 1), (20033, 2), (20037, 1), (20038, 1), (20039, 1), (20045, 1), (20046, 1), (20047, 1), (20053, 1), (20054, 1), (20055, 1), (20057, 2), (20059, 2), (20062, 1), (20063, 1), (20065, 2), (20066, 2), (20069, 1), (20071, 1), (20077, 3), (20078, 1), (20085, 1), (20087, 1), (20089, 2), (20091, 2), (20093, 1), (20094, 1), (20095, 1), (20101, 1), (20103, 1), (20105, 2), (20109, 1), (20110, 1), (20113, 2), (20114, 2), (20117, 1), (20118, 1), (20119, 1), (20126, 1), (20127, 1), (20129, 2), (20130, 2), (20131, 2), (20134, 1), (20135, 1), (20137, 2), (20141, 1), (20143, 1), (20146, 2), (20149, 1), (20153, 2), (20154, 2), (20155, 2), (20157, 1), (20158, 1), (20159, 1), (20161, 2), (20162, 4), (20165, 1), (20166, 3), (20167, 1), (20171, 2), (20173, 1), (20174, 1), (20177, 2), (20182, 1), (20183, 1), (20189, 1), (20190, 1), (20191, 1), (20194, 2), (20197, 1), (20198, 1), (20199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero101F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos101F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck101F

#print axioms MonskyCheck101F.sel_zero101F
#print axioms MonskyCheck101F.sel_pos101F
