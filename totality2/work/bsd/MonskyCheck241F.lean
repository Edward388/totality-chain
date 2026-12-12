/-
  bsd/MonskyCheck241F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 48001 ≤ n ≤ 48200, the lists of
  bsd/MonskyCheck241, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero241F   s₂(n) = 0 for every n in zeroList
    sel_pos241F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck241F
open MonskyCheck MonskyFast

def zeroList : List Nat := [48003, 48019, 48035, 48043, 48058, 48066, 48081, 48082, 48089, 48090, 48091, 48106, 48115, 48122, 48130, 48131, 48138, 48154, 48163, 48170, 48178, 48179, 48185, 48187]
def posList : List (Nat × Nat) := [(48001, 2), (48002, 2), (48005, 3), (48007, 1), (48009, 2), (48010, 2), (48011, 2), (48014, 1), (48017, 2), (48018, 2), (48021, 1), (48022, 1), (48023, 1), (48026, 2), (48027, 2), (48029, 1), (48030, 1), (48031, 1), (48034, 2), (48038, 1), (48039, 1), (48041, 2), (48045, 1), (48046, 1), (48047, 1), (48049, 2), (48053, 3), (48054, 1), (48055, 1), (48057, 2), (48059, 2), (48061, 1), (48062, 1), (48063, 3), (48065, 2), (48067, 2), (48070, 1), (48071, 1), (48073, 2), (48077, 1), (48079, 1), (48083, 2), (48085, 1), (48086, 1), (48093, 1), (48094, 1), (48095, 1), (48097, 2), (48098, 2), (48099, 2), (48101, 1), (48102, 3), (48103, 1), (48107, 2), (48109, 1), (48110, 1), (48111, 1), (48113, 2), (48117, 1), (48119, 1), (48121, 2), (48126, 1), (48127, 3), (48129, 2), (48133, 1), (48134, 1), (48135, 1), (48137, 2), (48142, 1), (48143, 1), (48145, 2), (48146, 2), (48147, 2), (48149, 1), (48151, 1), (48153, 2), (48155, 2), (48157, 1), (48161, 2), (48162, 2), (48166, 1), (48169, 2), (48171, 2), (48173, 1), (48174, 1), (48181, 1), (48182, 1), (48183, 1), (48189, 1), (48190, 1), (48191, 1), (48193, 2), (48194, 2), (48197, 1), (48198, 1), (48199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero241F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos241F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck241F

#print axioms MonskyCheck241F.sel_zero241F
#print axioms MonskyCheck241F.sel_pos241F
