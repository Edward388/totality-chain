/-
  bsd/MonskyCheck201F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 40001 ≤ n ≤ 40200, the lists of
  bsd/MonskyCheck201, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero201F   s₂(n) = 0 for every n in zeroList
    sel_pos201F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck201F
open MonskyCheck MonskyFast

def zeroList : List Nat := [40003, 40011, 40017, 40019, 40026, 40027, 40034, 40035, 40042, 40058, 40066, 40067, 40073, 40074, 40083, 40089, 40090, 40098, 40099, 40107, 40115, 40123, 40130, 40139, 40145, 40146, 40155, 40162, 40163, 40170, 40179, 40186]
def posList : List (Nat × Nat) := [(40001, 2), (40002, 2), (40006, 3), (40007, 1), (40009, 2), (40010, 2), (40013, 1), (40015, 1), (40018, 2), (40021, 1), (40022, 1), (40029, 1), (40030, 1), (40031, 1), (40037, 1), (40038, 3), (40039, 1), (40043, 2), (40045, 3), (40046, 1), (40047, 1), (40049, 2), (40054, 1), (40055, 1), (40057, 2), (40061, 1), (40062, 1), (40063, 1), (40065, 2), (40069, 1), (40070, 1), (40078, 1), (40079, 1), (40081, 2), (40085, 1), (40087, 1), (40091, 2), (40093, 1), (40094, 1), (40097, 2), (40101, 1), (40102, 1), (40103, 1), (40105, 2), (40106, 2), (40109, 1), (40110, 1), (40111, 1), (40114, 2), (40117, 1), (40118, 1), (40119, 1), (40121, 2), (40126, 1), (40127, 1), (40129, 2), (40133, 1), (40134, 1), (40135, 1), (40137, 2), (40138, 2), (40141, 3), (40142, 1), (40143, 1), (40147, 2), (40151, 1), (40153, 2), (40154, 2), (40157, 1), (40159, 3), (40161, 2), (40165, 3), (40166, 1), (40169, 2), (40173, 1), (40174, 1), (40177, 2), (40178, 2), (40181, 1), (40182, 1), (40183, 1), (40187, 2), (40189, 1), (40190, 1), (40191, 1), (40193, 2), (40195, 2), (40197, 1), (40198, 1), (40199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero201F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos201F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck201F

#print axioms MonskyCheck201F.sel_zero201F
#print axioms MonskyCheck201F.sel_pos201F
