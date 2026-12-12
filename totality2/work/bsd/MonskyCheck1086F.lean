/-
  bsd/MonskyCheck1086F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 217001 ≤ n ≤ 217200, the lists of
  bsd/MonskyCheck1086, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1086F   s₂(n) = 0 for every n in zeroList
    sel_pos1086F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1086F
open MonskyCheck MonskyFast

def zeroList : List Nat := [217002, 217003, 217010, 217018, 217019, 217027, 217034, 217041, 217042, 217043, 217049, 217051, 217059, 217065, 217066, 217067, 217082, 217090, 217091, 217099, 217105, 217114, 217122, 217129, 217130, 217137, 217139, 217155, 217162, 217163, 217171, 217178, 217187, 217193]
def posList : List (Nat × Nat) := [(217001, 2), (217005, 1), (217006, 1), (217007, 1), (217009, 2), (217011, 2), (217013, 1), (217014, 1), (217015, 1), (217022, 3), (217023, 1), (217029, 1), (217030, 1), (217031, 1), (217033, 2), (217037, 1), (217038, 1), (217045, 1), (217046, 1), (217047, 1), (217054, 3), (217055, 1), (217057, 2), (217058, 2), (217061, 1), (217063, 1), (217069, 1), (217077, 1), (217078, 1), (217079, 1), (217081, 2), (217085, 1), (217086, 1), (217087, 1), (217093, 3), (217094, 1), (217095, 1), (217097, 2), (217101, 1), (217102, 3), (217103, 1), (217106, 2), (217109, 1), (217110, 1), (217111, 1), (217113, 2), (217115, 2), (217117, 1), (217118, 1), (217121, 2), (217123, 2), (217126, 1), (217127, 1), (217131, 2), (217133, 1), (217135, 1), (217138, 2), (217141, 3), (217142, 1), (217145, 2), (217146, 2), (217147, 2), (217149, 1), (217151, 1), (217153, 2), (217154, 2), (217157, 1), (217158, 1), (217159, 1), (217166, 3), (217167, 1), (217169, 2), (217173, 1), (217174, 1), (217177, 4), (217181, 3), (217182, 1), (217183, 3), (217185, 2), (217189, 1), (217190, 1), (217191, 1), (217194, 2), (217198, 1), (217199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1086F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1086F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1086F

#print axioms MonskyCheck1086F.sel_zero1086F
#print axioms MonskyCheck1086F.sel_pos1086F
