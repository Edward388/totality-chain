/-
  bsd/MonskyCheck470F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 93801 ≤ n ≤ 94000, the lists of
  bsd/MonskyCheck470, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero470F   s₂(n) = 0 for every n in zeroList
    sel_pos470F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck470F
open MonskyCheck MonskyFast

def zeroList : List Nat := [93801, 93802, 93811, 93818, 93819, 93826, 93827, 93841, 93849, 93851, 93858, 93859, 93866, 93874, 93883, 93890, 93891, 93898, 93905, 93914, 93921, 93923, 93929, 93931, 93938, 93939, 93945, 93946, 93954, 93955, 93962, 93970, 93971, 93979, 93993, 93994]
def posList : List (Nat × Nat) := [(93803, 2), (93805, 1), (93806, 1), (93809, 2), (93810, 2), (93813, 1), (93814, 1), (93815, 1), (93817, 2), (93821, 1), (93822, 1), (93823, 1), (93829, 3), (93830, 1), (93831, 1), (93833, 2), (93837, 1), (93838, 1), (93839, 1), (93842, 2), (93846, 1), (93847, 1), (93853, 1), (93854, 3), (93855, 1), (93857, 4), (93862, 1), (93863, 1), (93865, 2), (93867, 2), (93869, 1), (93871, 1), (93873, 2), (93877, 1), (93878, 1), (93881, 2), (93882, 2), (93885, 1), (93886, 1), (93887, 1), (93889, 2), (93893, 1), (93894, 3), (93895, 1), (93899, 2), (93901, 1), (93902, 1), (93903, 1), (93907, 2), (93909, 1), (93910, 1), (93911, 1), (93913, 2), (93917, 1), (93918, 1), (93919, 1), (93922, 2), (93926, 1), (93927, 1), (93930, 2), (93934, 1), (93935, 1), (93937, 2), (93941, 1), (93943, 1), (93947, 2), (93949, 1), (93953, 2), (93957, 1), (93958, 1), (93959, 3), (93961, 2), (93963, 2), (93965, 1), (93966, 1), (93967, 1), (93973, 1), (93974, 1), (93977, 2), (93981, 1), (93983, 1), (93985, 2), (93986, 2), (93989, 3), (93990, 1), (93991, 3), (93995, 2), (93997, 1), (93998, 1), (93999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero470F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos470F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck470F

#print axioms MonskyCheck470F.sel_zero470F
#print axioms MonskyCheck470F.sel_pos470F
