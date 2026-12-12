/-
  bsd/MonskyCheck336F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 67001 ≤ n ≤ 67200, the lists of
  bsd/MonskyCheck336, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero336F   s₂(n) = 0 for every n in zeroList
    sel_pos336F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck336F
open MonskyCheck MonskyFast

def zeroList : List Nat := [67001, 67002, 67003, 67010, 67017, 67018, 67026, 67035, 67043, 67051, 67066, 67067, 67074, 67083, 67090, 67091, 67098, 67099, 67114, 67115, 67139, 67147, 67162, 67163, 67170, 67171, 67177, 67178, 67187]
def posList : List (Nat × Nat) := [(67006, 1), (67007, 1), (67009, 4), (67011, 2), (67013, 1), (67015, 3), (67019, 2), (67021, 1), (67022, 3), (67027, 2), (67029, 1), (67030, 1), (67031, 3), (67033, 2), (67037, 1), (67038, 1), (67039, 1), (67042, 2), (67045, 1), (67046, 1), (67047, 1), (67049, 2), (67053, 3), (67054, 1), (67055, 1), (67057, 2), (67058, 2), (67061, 1), (67062, 1), (67063, 1), (67065, 2), (67069, 1), (67070, 1), (67071, 1), (67073, 2), (67078, 1), (67079, 1), (67082, 2), (67085, 1), (67087, 1), (67089, 2), (67094, 1), (67097, 2), (67101, 1), (67102, 1), (67103, 1), (67105, 2), (67106, 2), (67107, 2), (67109, 1), (67110, 1), (67111, 1), (67117, 1), (67118, 1), (67119, 1), (67121, 2), (67123, 2), (67126, 1), (67127, 1), (67129, 2), (67133, 1), (67134, 1), (67135, 1), (67137, 2), (67138, 2), (67141, 1), (67142, 1), (67143, 1), (67145, 2), (67151, 1), (67153, 2), (67154, 2), (67157, 1), (67159, 1), (67161, 2), (67165, 1), (67166, 1), (67169, 2), (67173, 1), (67174, 1), (67181, 1), (67182, 1), (67186, 2), (67189, 1), (67190, 1), (67191, 1), (67193, 2), (67195, 2), (67197, 1), (67198, 1), (67199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero336F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos336F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck336F

#print axioms MonskyCheck336F.sel_zero336F
#print axioms MonskyCheck336F.sel_pos336F
