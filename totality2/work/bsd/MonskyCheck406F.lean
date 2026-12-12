/-
  bsd/MonskyCheck406F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 81001 ≤ n ≤ 81200, the lists of
  bsd/MonskyCheck406, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero406F   s₂(n) = 0 for every n in zeroList
    sel_pos406F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck406F
open MonskyCheck MonskyFast

def zeroList : List Nat := [81002, 81003, 81010, 81019, 81026, 81033, 81042, 81043, 81051, 81059, 81066, 81067, 81083, 81089, 81105, 81106, 81114, 81115, 81129, 81131, 81137, 81138, 81139, 81147, 81163, 81170, 81177, 81178, 81179, 81186, 81194, 81195]
def posList : List (Nat × Nat) := [(81001, 2), (81005, 1), (81006, 1), (81007, 1), (81011, 2), (81013, 1), (81014, 1), (81015, 1), (81017, 2), (81021, 1), (81022, 1), (81023, 1), (81029, 1), (81030, 1), (81031, 1), (81034, 2), (81035, 2), (81037, 1), (81038, 1), (81039, 1), (81041, 2), (81047, 1), (81049, 2), (81053, 1), (81055, 1), (81057, 2), (81058, 2), (81061, 1), (81062, 1), (81065, 2), (81069, 1), (81071, 1), (81073, 2), (81074, 2), (81077, 1), (81078, 3), (81079, 3), (81082, 2), (81085, 1), (81086, 1), (81087, 1), (81091, 2), (81093, 1), (81094, 1), (81097, 2), (81098, 2), (81101, 1), (81102, 1), (81103, 1), (81107, 2), (81109, 1), (81110, 1), (81111, 1), (81113, 2), (81118, 1), (81119, 1), (81121, 2), (81122, 2), (81123, 2), (81127, 1), (81130, 2), (81134, 1), (81141, 1), (81142, 1), (81143, 1), (81145, 2), (81146, 2), (81149, 1), (81151, 3), (81154, 2), (81155, 2), (81157, 1), (81158, 1), (81159, 1), (81161, 2), (81165, 1), (81166, 1), (81167, 1), (81169, 2), (81173, 1), (81174, 3), (81181, 1), (81182, 1), (81183, 1), (81185, 4), (81187, 2), (81190, 1), (81197, 1), (81199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero406F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos406F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck406F

#print axioms MonskyCheck406F.sel_zero406F
#print axioms MonskyCheck406F.sel_pos406F
