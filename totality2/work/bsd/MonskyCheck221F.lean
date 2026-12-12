/-
  bsd/MonskyCheck221F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 44001 ≤ n ≤ 44200, the lists of
  bsd/MonskyCheck221, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero221F   s₂(n) = 0 for every n in zeroList
    sel_pos221F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck221F
open MonskyCheck MonskyFast

def zeroList : List Nat := [44011, 44018, 44026, 44027, 44033, 44035, 44043, 44049, 44058, 44059, 44065, 44066, 44074, 44083, 44097, 44099, 44106, 44121, 44122, 44123, 44130, 44131, 44153, 44169, 44170, 44171, 44179, 44186, 44193, 44194]
def posList : List (Nat × Nat) := [(44003, 2), (44005, 1), (44006, 1), (44007, 1), (44009, 2), (44013, 1), (44014, 1), (44015, 1), (44017, 2), (44021, 1), (44022, 1), (44023, 1), (44029, 1), (44030, 1), (44031, 1), (44034, 2), (44038, 3), (44039, 1), (44041, 2), (44045, 1), (44047, 1), (44053, 1), (44054, 1), (44057, 2), (44061, 1), (44062, 1), (44063, 1), (44067, 2), (44069, 1), (44070, 1), (44071, 1), (44077, 1), (44078, 1), (44079, 1), (44081, 4), (44085, 1), (44086, 1), (44087, 1), (44089, 2), (44090, 2), (44093, 1), (44094, 1), (44095, 1), (44098, 2), (44101, 1), (44102, 1), (44103, 3), (44105, 2), (44107, 2), (44110, 3), (44111, 1), (44113, 2), (44114, 2), (44115, 2), (44117, 3), (44119, 1), (44126, 1), (44129, 2), (44133, 1), (44134, 1), (44135, 3), (44137, 2), (44138, 2), (44139, 2), (44141, 3), (44142, 1), (44143, 1), (44146, 2), (44147, 2), (44151, 1), (44155, 2), (44157, 1), (44158, 1), (44159, 1), (44161, 2), (44162, 2), (44166, 3), (44167, 1), (44173, 1), (44174, 1), (44177, 2), (44178, 2), (44182, 1), (44183, 1), (44185, 2), (44187, 2), (44189, 1), (44191, 1), (44195, 2), (44197, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero221F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos221F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck221F

#print axioms MonskyCheck221F.sel_zero221F
#print axioms MonskyCheck221F.sel_pos221F
