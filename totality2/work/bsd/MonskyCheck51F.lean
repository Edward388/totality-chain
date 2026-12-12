/-
  bsd/MonskyCheck51F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 10001 ≤ n ≤ 10200, the lists of
  bsd/MonskyCheck51, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero51F   s₂(n) = 0 for every n in zeroList
    sel_pos51F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck51F
open MonskyCheck MonskyFast

def zeroList : List Nat := [10002, 10019, 10034, 10041, 10042, 10058, 10067, 10091, 10099, 10105, 10113, 10114, 10122, 10123, 10130, 10139, 10147, 10153, 10154, 10155, 10163, 10185, 10186, 10194]
def posList : List (Nat × Nat) := [(10001, 4), (10003, 2), (10005, 1), (10006, 1), (10007, 1), (10009, 2), (10010, 2), (10011, 2), (10013, 1), (10014, 1), (10015, 1), (10018, 2), (10021, 1), (10022, 1), (10023, 1), (10027, 2), (10029, 1), (10030, 1), (10031, 1), (10033, 2), (10037, 1), (10038, 1), (10039, 1), (10046, 1), (10047, 1), (10049, 2), (10054, 1), (10055, 1), (10057, 2), (10059, 2), (10061, 1), (10063, 1), (10065, 2), (10066, 2), (10069, 1), (10070, 1), (10073, 2), (10074, 4), (10077, 1), (10078, 1), (10079, 1), (10081, 4), (10083, 2), (10085, 1), (10087, 1), (10090, 2), (10093, 1), (10095, 1), (10097, 2), (10101, 1), (10102, 1), (10103, 1), (10106, 2), (10109, 1), (10110, 1), (10111, 1), (10117, 1), (10118, 1), (10119, 1), (10121, 2), (10126, 1), (10127, 1), (10129, 2), (10131, 2), (10133, 1), (10135, 1), (10137, 2), (10138, 2), (10141, 1), (10142, 1), (10145, 2), (10146, 2), (10149, 1), (10151, 1), (10157, 1), (10158, 1), (10159, 1), (10162, 2), (10165, 1), (10166, 1), (10167, 1), (10169, 2), (10171, 2), (10173, 1), (10174, 1), (10177, 2), (10178, 2), (10181, 1), (10182, 1), (10183, 3), (10187, 2), (10189, 1), (10190, 1), (10191, 1), (10193, 2), (10195, 2), (10198, 1), (10199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero51F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos51F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck51F

#print axioms MonskyCheck51F.sel_zero51F
#print axioms MonskyCheck51F.sel_pos51F
