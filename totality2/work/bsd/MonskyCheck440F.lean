/-
  bsd/MonskyCheck440F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 87801 ≤ n ≤ 88000, the lists of
  bsd/MonskyCheck440, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero440F   s₂(n) = 0 for every n in zeroList
    sel_pos440F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck440F
open MonskyCheck MonskyFast

def zeroList : List Nat := [87802, 87803, 87810, 87811, 87835, 87851, 87866, 87874, 87889, 87891, 87897, 87898, 87899, 87907, 87913, 87915, 87923, 87931, 87945, 87946, 87954, 87963, 87969, 87971, 87979, 87986, 87987, 87994]
def posList : List (Nat × Nat) := [(87801, 2), (87805, 1), (87806, 1), (87807, 1), (87809, 2), (87815, 3), (87817, 4), (87818, 2), (87819, 2), (87821, 1), (87823, 1), (87826, 2), (87827, 2), (87829, 1), (87830, 1), (87833, 2), (87834, 2), (87837, 1), (87838, 1), (87839, 3), (87841, 4), (87842, 2), (87843, 2), (87845, 3), (87847, 1), (87853, 1), (87854, 1), (87855, 1), (87859, 2), (87861, 1), (87862, 1), (87863, 1), (87865, 2), (87869, 1), (87870, 3), (87871, 3), (87873, 2), (87877, 1), (87878, 1), (87879, 1), (87881, 2), (87882, 2), (87883, 2), (87886, 1), (87887, 1), (87890, 2), (87893, 3), (87895, 1), (87901, 1), (87902, 1), (87905, 2), (87909, 1), (87910, 1), (87911, 1), (87914, 2), (87917, 1), (87918, 1), (87919, 1), (87922, 2), (87926, 1), (87927, 1), (87929, 2), (87933, 1), (87934, 1), (87935, 1), (87937, 2), (87938, 2), (87941, 1), (87942, 1), (87943, 1), (87947, 2), (87949, 3), (87951, 1), (87953, 4), (87958, 1), (87959, 1), (87961, 2), (87962, 2), (87965, 1), (87970, 2), (87973, 1), (87974, 1), (87977, 2), (87978, 2), (87981, 1), (87982, 1), (87983, 3), (87985, 2), (87989, 1), (87990, 1), (87991, 1), (87995, 2), (87997, 1), (87998, 3), (87999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero440F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos440F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck440F

#print axioms MonskyCheck440F.sel_zero440F
#print axioms MonskyCheck440F.sel_pos440F
