/-
  bsd/MonskyCheck136F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 27001 ≤ n ≤ 27200, the lists of
  bsd/MonskyCheck136, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero136F   s₂(n) = 0 for every n in zeroList
    sel_pos136F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck136F
open MonskyCheck MonskyFast

def zeroList : List Nat := [27001, 27010, 27011, 27019, 27033, 27034, 27035, 27042, 27043, 27049, 27051, 27057, 27058, 27059, 27066, 27067, 27083, 27091, 27105, 27107, 27113, 27114, 27115, 27123, 27129, 27130, 27131, 27137, 27138, 27139, 27170, 27177, 27179, 27194]
def posList : List (Nat × Nat) := [(27002, 2), (27003, 2), (27005, 1), (27006, 1), (27007, 3), (27013, 1), (27014, 1), (27015, 3), (27017, 2), (27021, 1), (27022, 1), (27023, 1), (27026, 2), (27029, 1), (27030, 1), (27031, 1), (27037, 1), (27038, 1), (27039, 1), (27041, 2), (27046, 1), (27047, 1), (27053, 3), (27055, 1), (27061, 1), (27062, 1), (27065, 2), (27069, 1), (27070, 1), (27071, 1), (27073, 2), (27074, 2), (27077, 1), (27078, 3), (27079, 1), (27082, 2), (27085, 1), (27086, 1), (27087, 1), (27089, 2), (27093, 1), (27094, 1), (27095, 1), (27098, 2), (27101, 3), (27102, 1), (27103, 1), (27106, 2), (27109, 1), (27110, 1), (27111, 1), (27118, 1), (27119, 1), (27121, 2), (27122, 2), (27127, 1), (27133, 1), (27134, 1), (27141, 1), (27142, 1), (27143, 1), (27145, 2), (27147, 2), (27149, 3), (27151, 1), (27154, 2), (27155, 2), (27157, 3), (27158, 1), (27159, 1), (27161, 2), (27163, 2), (27165, 1), (27167, 1), (27169, 2), (27173, 3), (27174, 1), (27178, 2), (27181, 1), (27182, 1), (27183, 1), (27185, 2), (27186, 2), (27187, 2), (27190, 1), (27191, 1), (27193, 2), (27197, 1), (27199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero136F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos136F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck136F

#print axioms MonskyCheck136F.sel_zero136F
#print axioms MonskyCheck136F.sel_pos136F
