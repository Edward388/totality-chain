/-
  bsd/MonskyCheck306F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 61001 ≤ n ≤ 61200, the lists of
  bsd/MonskyCheck306, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero306F   s₂(n) = 0 for every n in zeroList
    sel_pos306F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck306F
open MonskyCheck MonskyFast

def zeroList : List Nat := [61010, 61018, 61026, 61027, 61034, 61035, 61041, 61043, 61051, 61066, 61090, 61091, 61097, 61099, 61107, 61113, 61114, 61115, 61130, 61131, 61138, 61145, 61177, 61179, 61187, 61193, 61194]
def posList : List (Nat × Nat) := [(61001, 2), (61003, 2), (61006, 1), (61007, 1), (61013, 1), (61014, 1), (61015, 1), (61019, 2), (61021, 1), (61022, 1), (61023, 1), (61030, 1), (61031, 1), (61033, 2), (61037, 1), (61039, 1), (61042, 2), (61045, 3), (61046, 3), (61049, 2), (61053, 1), (61055, 1), (61057, 2), (61058, 2), (61059, 2), (61061, 1), (61062, 3), (61063, 1), (61067, 2), (61069, 1), (61070, 1), (61071, 1), (61073, 2), (61077, 1), (61078, 1), (61079, 1), (61081, 2), (61082, 2), (61085, 1), (61086, 1), (61087, 3), (61089, 2), (61093, 1), (61094, 3), (61095, 1), (61098, 2), (61102, 1), (61106, 2), (61109, 3), (61111, 3), (61117, 1), (61118, 1), (61121, 2), (61122, 2), (61123, 2), (61126, 1), (61127, 1), (61129, 2), (61133, 1), (61134, 1), (61135, 1), (61139, 2), (61141, 1), (61142, 1), (61143, 1), (61147, 2), (61149, 1), (61151, 1), (61153, 2), (61154, 2), (61157, 1), (61158, 1), (61159, 3), (61161, 2), (61162, 2), (61163, 2), (61165, 1), (61166, 1), (61167, 1), (61169, 2), (61170, 2), (61171, 2), (61174, 3), (61181, 3), (61183, 1), (61185, 2), (61186, 2), (61189, 1), (61190, 1), (61195, 2), (61197, 1), (61198, 1), (61199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero306F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos306F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck306F

#print axioms MonskyCheck306F.sel_zero306F
#print axioms MonskyCheck306F.sel_pos306F
