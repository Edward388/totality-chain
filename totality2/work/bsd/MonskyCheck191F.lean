/-
  bsd/MonskyCheck191F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 38001 ≤ n ≤ 38200, the lists of
  bsd/MonskyCheck191, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero191F   s₂(n) = 0 for every n in zeroList
    sel_pos191F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck191F
open MonskyCheck MonskyFast

def zeroList : List Nat := [38001, 38003, 38010, 38011, 38019, 38026, 38035, 38042, 38051, 38057, 38058, 38059, 38065, 38067, 38074, 38083, 38098, 38107, 38121, 38129, 38130, 38137, 38138, 38139, 38145, 38147, 38155, 38170, 38185, 38186]
def posList : List (Nat × Nat) := [(38002, 2), (38005, 1), (38006, 1), (38009, 2), (38013, 1), (38014, 1), (38015, 1), (38017, 2), (38018, 2), (38021, 3), (38022, 3), (38023, 1), (38027, 2), (38029, 1), (38030, 1), (38031, 1), (38033, 2), (38037, 1), (38038, 1), (38039, 1), (38041, 2), (38045, 1), (38046, 1), (38047, 1), (38049, 2), (38053, 1), (38054, 1), (38055, 1), (38062, 1), (38063, 1), (38066, 2), (38069, 1), (38071, 1), (38077, 3), (38078, 3), (38081, 4), (38082, 2), (38085, 1), (38086, 3), (38087, 3), (38089, 2), (38090, 2), (38091, 2), (38093, 1), (38094, 1), (38095, 1), (38099, 2), (38101, 1), (38102, 1), (38103, 1), (38105, 2), (38109, 1), (38110, 1), (38111, 3), (38113, 2), (38114, 2), (38117, 1), (38118, 1), (38119, 1), (38123, 2), (38126, 1), (38127, 1), (38131, 2), (38134, 1), (38135, 1), (38141, 1), (38143, 1), (38146, 2), (38149, 1), (38153, 2), (38154, 2), (38157, 1), (38158, 1), (38159, 1), (38161, 2), (38162, 2), (38163, 2), (38165, 1), (38166, 3), (38167, 1), (38173, 1), (38174, 1), (38177, 2), (38179, 2), (38181, 1), (38182, 3), (38183, 1), (38189, 1), (38190, 1), (38191, 1), (38193, 2), (38195, 2), (38197, 1), (38198, 1), (38199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero191F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos191F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck191F

#print axioms MonskyCheck191F.sel_zero191F
#print axioms MonskyCheck191F.sel_pos191F
