/-
  bsd/MonskyCheck786F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 157001 ≤ n ≤ 157200, the lists of
  bsd/MonskyCheck786, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero786F   s₂(n) = 0 for every n in zeroList
    sel_pos786F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck786F
open MonskyCheck MonskyFast

def zeroList : List Nat := [157002, 157011, 157018, 157019, 157026, 157027, 157034, 157043, 157051, 157067, 157073, 157074, 157082, 157083, 157089, 157090, 157114, 157130, 157137, 157139, 157147, 157155, 157161, 157162, 157163, 157178, 157187]
def posList : List (Nat × Nat) := [(157003, 2), (157006, 1), (157007, 1), (157009, 2), (157010, 2), (157013, 1), (157015, 1), (157017, 2), (157021, 1), (157022, 1), (157029, 1), (157030, 1), (157031, 1), (157033, 2), (157037, 1), (157038, 1), (157039, 1), (157042, 4), (157046, 1), (157047, 1), (157049, 2), (157053, 1), (157054, 1), (157055, 1), (157057, 2), (157061, 1), (157062, 1), (157063, 3), (157065, 2), (157066, 2), (157069, 1), (157070, 1), (157071, 1), (157078, 1), (157079, 1), (157081, 2), (157085, 1), (157087, 1), (157091, 2), (157093, 3), (157097, 2), (157098, 2), (157099, 2), (157101, 1), (157102, 1), (157103, 1), (157105, 2), (157106, 2), (157107, 2), (157109, 1), (157110, 1), (157111, 1), (157117, 1), (157118, 1), (157119, 1), (157121, 2), (157123, 2), (157126, 1), (157127, 1), (157129, 2), (157133, 1), (157134, 1), (157135, 1), (157138, 2), (157141, 1), (157142, 1), (157145, 2), (157146, 2), (157151, 1), (157153, 4), (157154, 2), (157157, 1), (157159, 3), (157166, 1), (157169, 4), (157171, 2), (157173, 1), (157174, 1), (157177, 2), (157181, 1), (157182, 1), (157183, 1), (157186, 2), (157189, 1), (157190, 1), (157191, 1), (157193, 2), (157195, 2), (157197, 1), (157198, 1), (157199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero786F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos786F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck786F

#print axioms MonskyCheck786F.sel_zero786F
#print axioms MonskyCheck786F.sel_pos786F
