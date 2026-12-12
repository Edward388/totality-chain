/-
  bsd/MonskyCheck426F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 85001 ≤ n ≤ 85200, the lists of
  bsd/MonskyCheck426, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero426F   s₂(n) = 0 for every n in zeroList
    sel_pos426F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck426F
open MonskyCheck MonskyFast

def zeroList : List Nat := [85002, 85010, 85017, 85018, 85019, 85026, 85027, 85033, 85034, 85035, 85042, 85051, 85066, 85067, 85082, 85089, 85091, 85097, 85098, 85099, 85107, 85114, 85123, 85130, 85137, 85146, 85147, 85161, 85170, 85177, 85178]
def posList : List (Nat × Nat) := [(85001, 2), (85003, 2), (85006, 1), (85009, 2), (85011, 2), (85013, 1), (85021, 1), (85022, 3), (85029, 1), (85030, 1), (85031, 1), (85037, 1), (85038, 1), (85039, 1), (85043, 2), (85045, 1), (85046, 1), (85047, 1), (85049, 2), (85053, 1), (85055, 1), (85057, 2), (85058, 2), (85061, 1), (85062, 1), (85065, 2), (85069, 3), (85070, 1), (85071, 1), (85073, 2), (85074, 2), (85078, 1), (85079, 1), (85081, 2), (85083, 2), (85085, 1), (85087, 1), (85090, 2), (85093, 1), (85094, 1), (85101, 1), (85102, 3), (85103, 1), (85105, 2), (85106, 2), (85109, 1), (85110, 1), (85111, 1), (85115, 2), (85117, 1), (85118, 1), (85119, 1), (85121, 2), (85126, 1), (85127, 3), (85129, 2), (85133, 1), (85134, 1), (85135, 1), (85138, 2), (85139, 2), (85141, 1), (85142, 1), (85143, 1), (85145, 2), (85151, 1), (85153, 2), (85154, 2), (85155, 2), (85157, 1), (85159, 1), (85163, 2), (85165, 1), (85166, 1), (85171, 2), (85173, 1), (85174, 1), (85179, 2), (85181, 1), (85182, 1), (85183, 1), (85186, 2), (85187, 2), (85189, 3), (85190, 1), (85191, 3), (85193, 2), (85195, 2), (85197, 3), (85198, 1), (85199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero426F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos426F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck426F

#print axioms MonskyCheck426F.sel_zero426F
#print axioms MonskyCheck426F.sel_pos426F
