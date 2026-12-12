/-
  bsd/MonskyCheck71F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 14001 ≤ n ≤ 14200, the lists of
  bsd/MonskyCheck71, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero71F   s₂(n) = 0 for every n in zeroList
    sel_pos71F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck71F
open MonskyCheck MonskyFast

def zeroList : List Nat := [14001, 14010, 14011, 14017, 14018, 14019, 14026, 14034, 14041, 14042, 14051, 14059, 14066, 14073, 14082, 14083, 14098, 14099, 14105, 14107, 14113, 14115, 14131, 14137, 14138, 14145, 14146, 14147, 14163, 14169, 14171, 14179, 14195]
def posList : List (Nat × Nat) := [(14002, 2), (14003, 2), (14005, 3), (14006, 1), (14007, 1), (14009, 2), (14015, 1), (14021, 1), (14023, 1), (14029, 1), (14030, 1), (14033, 2), (14035, 2), (14037, 1), (14038, 1), (14039, 1), (14043, 2), (14046, 1), (14047, 1), (14053, 1), (14054, 1), (14055, 1), (14057, 2), (14061, 1), (14062, 3), (14065, 2), (14069, 1), (14070, 1), (14071, 1), (14074, 2), (14077, 1), (14078, 1), (14081, 2), (14086, 1), (14087, 1), (14089, 2), (14090, 2), (14091, 2), (14093, 3), (14095, 1), (14097, 2), (14101, 1), (14102, 3), (14106, 2), (14109, 1), (14110, 1), (14111, 3), (14114, 2), (14117, 1), (14118, 1), (14119, 3), (14122, 2), (14123, 2), (14126, 3), (14127, 1), (14129, 2), (14133, 3), (14134, 1), (14135, 1), (14141, 1), (14142, 1), (14143, 1), (14149, 1), (14151, 1), (14153, 2), (14154, 2), (14155, 2), (14158, 1), (14159, 1), (14162, 4), (14165, 1), (14167, 1), (14170, 2), (14173, 1), (14174, 1), (14177, 2), (14178, 2), (14181, 1), (14182, 1), (14183, 1), (14185, 2), (14186, 2), (14187, 2), (14189, 1), (14190, 1), (14191, 1), (14194, 2), (14197, 1), (14198, 1), (14199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero71F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos71F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck71F

#print axioms MonskyCheck71F.sel_zero71F
#print axioms MonskyCheck71F.sel_pos71F
