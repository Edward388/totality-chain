/-
  bsd/MonskyCheck451F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 90001 ≤ n ≤ 90200, the lists of
  bsd/MonskyCheck451, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero451F   s₂(n) = 0 for every n in zeroList
    sel_pos451F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck451F
open MonskyCheck MonskyFast

def zeroList : List Nat := [90002, 90003, 90011, 90019, 90026, 90033, 90034, 90041, 90051, 90057, 90059, 90066, 90067, 90091, 90097, 90098, 90105, 90106, 90107, 90122, 90123, 90130, 90138, 90154, 90155, 90163, 90170, 90177, 90178, 90179, 90186, 90187, 90194]
def posList : List (Nat × Nat) := [(90001, 2), (90005, 1), (90006, 1), (90007, 1), (90010, 2), (90014, 1), (90015, 3), (90017, 2), (90021, 1), (90022, 1), (90023, 1), (90029, 3), (90030, 3), (90031, 1), (90035, 2), (90037, 1), (90038, 1), (90039, 1), (90042, 2), (90043, 2), (90046, 1), (90047, 1), (90049, 2), (90053, 1), (90055, 1), (90058, 2), (90061, 1), (90065, 2), (90069, 1), (90070, 1), (90071, 1), (90073, 2), (90074, 2), (90078, 1), (90079, 1), (90082, 2), (90083, 2), (90085, 1), (90086, 1), (90087, 1), (90089, 2), (90093, 1), (90094, 1), (90095, 1), (90101, 1), (90102, 1), (90103, 1), (90109, 1), (90110, 1), (90113, 2), (90114, 2), (90115, 2), (90118, 1), (90119, 1), (90121, 2), (90127, 1), (90129, 2), (90131, 2), (90133, 1), (90134, 1), (90137, 2), (90139, 2), (90141, 1), (90142, 1), (90143, 1), (90146, 2), (90147, 2), (90149, 1), (90151, 3), (90157, 3), (90158, 1), (90159, 1), (90161, 2), (90165, 1), (90166, 1), (90167, 1), (90169, 2), (90173, 1), (90174, 3), (90181, 1), (90182, 1), (90183, 1), (90185, 2), (90190, 1), (90191, 1), (90193, 2), (90195, 2), (90197, 1), (90199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero451F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos451F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck451F

#print axioms MonskyCheck451F.sel_zero451F
#print axioms MonskyCheck451F.sel_pos451F
