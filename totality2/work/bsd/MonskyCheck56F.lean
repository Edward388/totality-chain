/-
  bsd/MonskyCheck56F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 11001 ≤ n ≤ 11200, the lists of
  bsd/MonskyCheck56, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero56F   s₂(n) = 0 for every n in zeroList
    sel_pos56F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck56F
open MonskyCheck MonskyFast

def zeroList : List Nat := [11001, 11002, 11003, 11018, 11026, 11027, 11033, 11035, 11049, 11051, 11058, 11059, 11073, 11083, 11090, 11098, 11099, 11114, 11121, 11122, 11130, 11131, 11145, 11146, 11153, 11155, 11162, 11170, 11171, 11194]
def posList : List (Nat × Nat) := [(11005, 3), (11006, 1), (11009, 2), (11010, 2), (11013, 1), (11014, 1), (11015, 1), (11017, 2), (11019, 2), (11021, 1), (11022, 1), (11023, 1), (11029, 3), (11030, 1), (11031, 1), (11037, 1), (11038, 1), (11039, 1), (11041, 2), (11042, 2), (11046, 1), (11047, 1), (11053, 1), (11054, 1), (11055, 1), (11057, 2), (11062, 1), (11063, 1), (11065, 2), (11066, 2), (11067, 2), (11069, 1), (11071, 1), (11077, 1), (11078, 1), (11081, 2), (11082, 2), (11085, 1), (11086, 1), (11087, 1), (11089, 2), (11091, 2), (11093, 1), (11095, 1), (11101, 1), (11102, 1), (11103, 1), (11105, 2), (11107, 2), (11110, 1), (11111, 3), (11113, 2), (11117, 1), (11118, 1), (11119, 1), (11126, 1), (11127, 1), (11129, 2), (11134, 1), (11135, 1), (11137, 2), (11138, 2), (11139, 2), (11141, 3), (11143, 1), (11147, 2), (11149, 1), (11157, 1), (11158, 1), (11159, 1), (11161, 2), (11165, 1), (11166, 1), (11167, 1), (11173, 1), (11174, 1), (11177, 2), (11179, 2), (11181, 1), (11182, 1), (11183, 1), (11185, 2), (11186, 2), (11189, 1), (11190, 1), (11193, 2), (11195, 2), (11197, 1), (11198, 1), (11199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero56F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos56F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck56F

#print axioms MonskyCheck56F.sel_zero56F
#print axioms MonskyCheck56F.sel_pos56F
