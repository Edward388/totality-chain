/-
  bsd/MonskyCheck81F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 16001 ≤ n ≤ 16200, the lists of
  bsd/MonskyCheck81, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero81F   s₂(n) = 0 for every n in zeroList
    sel_pos81F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck81F
open MonskyCheck MonskyFast

def zeroList : List Nat := [16026, 16041, 16042, 16049, 16058, 16059, 16066, 16067, 16082, 16091, 16098, 16099, 16106, 16113, 16115, 16123, 16130, 16131, 16138, 16139, 16161, 16163, 16169, 16171, 16179, 16186, 16187, 16194]
def posList : List (Nat × Nat) := [(16001, 2), (16003, 2), (16005, 1), (16006, 1), (16007, 1), (16009, 2), (16010, 2), (16013, 1), (16014, 1), (16015, 1), (16017, 2), (16018, 2), (16019, 2), (16021, 3), (16022, 1), (16027, 2), (16030, 1), (16031, 1), (16033, 2), (16034, 2), (16035, 2), (16037, 1), (16039, 1), (16043, 2), (16045, 3), (16046, 1), (16051, 2), (16053, 1), (16054, 1), (16057, 2), (16061, 1), (16062, 1), (16063, 1), (16069, 1), (16070, 1), (16071, 1), (16073, 2), (16077, 1), (16078, 1), (16079, 3), (16081, 2), (16085, 1), (16086, 1), (16087, 1), (16089, 2), (16090, 2), (16094, 1), (16095, 3), (16097, 2), (16102, 1), (16103, 1), (16105, 2), (16107, 2), (16109, 1), (16111, 1), (16114, 2), (16117, 1), (16118, 1), (16122, 2), (16126, 1), (16127, 1), (16133, 1), (16134, 3), (16135, 1), (16141, 1), (16142, 1), (16143, 1), (16145, 2), (16147, 2), (16149, 1), (16151, 3), (16153, 2), (16154, 2), (16157, 1), (16158, 1), (16159, 3), (16162, 2), (16165, 1), (16166, 3), (16167, 1), (16174, 1), (16177, 2), (16178, 2), (16181, 1), (16183, 1), (16185, 2), (16189, 1), (16190, 1), (16193, 2), (16195, 2), (16197, 1), (16198, 1), (16199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero81F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos81F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck81F

#print axioms MonskyCheck81F.sel_zero81F
#print axioms MonskyCheck81F.sel_pos81F
