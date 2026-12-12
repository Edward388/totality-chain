/-
  bsd/MonskyCheck415F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 82801 ≤ n ≤ 83000, the lists of
  bsd/MonskyCheck415, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero415F   s₂(n) = 0 for every n in zeroList
    sel_pos415F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck415F
open MonskyCheck MonskyFast

def zeroList : List Nat := [82802, 82811, 82826, 82833, 82834, 82835, 82841, 82842, 82843, 82851, 82857, 82858, 82874, 82882, 82883, 82891, 82897, 82898, 82905, 82906, 82907, 82914, 82923, 82929, 82930, 82939, 82946, 82947, 82954, 82955, 82963, 82970, 82985, 82986, 82987]
def posList : List (Nat × Nat) := [(82801, 2), (82803, 2), (82805, 3), (82806, 1), (82807, 3), (82813, 1), (82814, 1), (82815, 3), (82817, 2), (82819, 2), (82821, 1), (82822, 1), (82823, 3), (82829, 1), (82830, 1), (82831, 1), (82837, 1), (82838, 1), (82839, 1), (82846, 1), (82847, 1), (82849, 2), (82853, 1), (82855, 1), (82861, 1), (82862, 1), (82865, 2), (82866, 2), (82867, 2), (82869, 1), (82870, 1), (82871, 3), (82873, 2), (82877, 1), (82878, 1), (82879, 1), (82886, 1), (82887, 1), (82889, 2), (82893, 1), (82894, 3), (82895, 3), (82901, 1), (82902, 3), (82903, 1), (82909, 3), (82910, 1), (82911, 1), (82913, 2), (82915, 2), (82918, 1), (82919, 1), (82921, 2), (82922, 2), (82927, 1), (82931, 2), (82933, 1), (82934, 1), (82937, 2), (82938, 4), (82941, 1), (82942, 3), (82945, 2), (82949, 1), (82951, 1), (82958, 1), (82959, 1), (82961, 2), (82965, 1), (82966, 1), (82967, 1), (82969, 2), (82973, 1), (82974, 1), (82977, 2), (82978, 2), (82981, 1), (82982, 1), (82983, 1), (82990, 1), (82991, 1), (82993, 2), (82994, 2), (82995, 2), (82997, 1), (82999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero415F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos415F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck415F

#print axioms MonskyCheck415F.sel_zero415F
#print axioms MonskyCheck415F.sel_pos415F
