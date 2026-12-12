/-
  bsd/MonskyCheck181F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 36001 ≤ n ≤ 36200, the lists of
  bsd/MonskyCheck181, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero181F   s₂(n) = 0 for every n in zeroList
    sel_pos181F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck181F
open MonskyCheck MonskyFast

def zeroList : List Nat := [36003, 36011, 36019, 36026, 36033, 36034, 36035, 36042, 36049, 36066, 36067, 36074, 36083, 36091, 36105, 36106, 36107, 36122, 36123, 36129, 36130, 36131, 36138, 36154, 36155, 36170, 36177, 36187, 36195]
def posList : List (Nat × Nat) := [(36001, 2), (36002, 2), (36005, 1), (36006, 1), (36007, 1), (36010, 2), (36013, 1), (36014, 1), (36017, 2), (36021, 1), (36022, 1), (36023, 1), (36029, 1), (36030, 3), (36031, 3), (36037, 1), (36038, 1), (36039, 1), (36041, 2), (36043, 2), (36046, 1), (36047, 1), (36051, 2), (36053, 1), (36055, 1), (36057, 2), (36059, 2), (36061, 1), (36062, 1), (36065, 2), (36069, 1), (36070, 1), (36071, 3), (36073, 2), (36077, 1), (36078, 1), (36079, 1), (36082, 2), (36085, 1), (36086, 1), (36087, 1), (36089, 2), (36093, 1), (36094, 1), (36095, 1), (36097, 2), (36098, 2), (36101, 1), (36102, 3), (36103, 3), (36109, 1), (36110, 1), (36111, 1), (36114, 2), (36115, 2), (36118, 1), (36119, 1), (36121, 4), (36127, 1), (36133, 1), (36134, 1), (36137, 2), (36139, 2), (36141, 1), (36142, 3), (36143, 3), (36145, 2), (36146, 2), (36147, 2), (36149, 1), (36151, 1), (36157, 1), (36158, 1), (36159, 1), (36161, 2), (36165, 1), (36167, 1), (36169, 2), (36173, 1), (36174, 1), (36178, 2), (36181, 1), (36182, 1), (36183, 1), (36185, 2), (36186, 2), (36190, 1), (36191, 1), (36193, 4), (36194, 2), (36197, 1), (36199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero181F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos181F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck181F

#print axioms MonskyCheck181F.sel_zero181F
#print axioms MonskyCheck181F.sel_pos181F
