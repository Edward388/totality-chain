/-
  bsd/MonskyCheck346F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 69001 ≤ n ≤ 69200, the lists of
  bsd/MonskyCheck346, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero346F   s₂(n) = 0 for every n in zeroList
    sel_pos346F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck346F
open MonskyCheck MonskyFast

def zeroList : List Nat := [69002, 69009, 69011, 69018, 69019, 69027, 69033, 69034, 69035, 69042, 69043, 69059, 69065, 69067, 69081, 69082, 69089, 69098, 69106, 69122, 69130, 69153, 69162, 69163, 69170, 69171, 69177, 69178, 69187]
def posList : List (Nat × Nat) := [(69001, 2), (69005, 1), (69006, 1), (69007, 3), (69010, 2), (69013, 1), (69014, 1), (69015, 3), (69017, 2), (69022, 1), (69023, 1), (69026, 2), (69029, 1), (69031, 1), (69037, 1), (69038, 1), (69045, 1), (69046, 1), (69047, 1), (69049, 2), (69051, 2), (69053, 1), (69054, 1), (69055, 1), (69058, 2), (69061, 1), (69062, 1), (69063, 1), (69069, 1), (69070, 1), (69073, 2), (69074, 2), (69077, 1), (69078, 1), (69079, 1), (69083, 2), (69085, 3), (69086, 1), (69087, 1), (69094, 3), (69095, 1), (69097, 2), (69099, 2), (69101, 1), (69103, 1), (69105, 2), (69107, 2), (69109, 1), (69110, 1), (69113, 2), (69114, 2), (69115, 2), (69117, 1), (69118, 3), (69119, 1), (69123, 2), (69126, 1), (69127, 1), (69131, 2), (69133, 1), (69134, 1), (69135, 1), (69137, 2), (69141, 1), (69142, 1), (69143, 1), (69145, 2), (69146, 4), (69149, 1), (69151, 1), (69154, 2), (69155, 2), (69157, 1), (69158, 1), (69159, 1), (69161, 2), (69166, 1), (69167, 1), (69173, 3), (69179, 2), (69181, 1), (69182, 1), (69185, 2), (69186, 2), (69189, 1), (69190, 1), (69191, 1), (69193, 2), (69194, 2), (69195, 2), (69197, 1), (69198, 1), (69199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero346F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos346F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck346F

#print axioms MonskyCheck346F.sel_zero346F
#print axioms MonskyCheck346F.sel_pos346F
