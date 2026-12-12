/-
  bsd/MonskyCheck230F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 45801 ≤ n ≤ 46000, the lists of
  bsd/MonskyCheck230, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero230F   s₂(n) = 0 for every n in zeroList
    sel_pos230F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck230F
open MonskyCheck MonskyFast

def zeroList : List Nat := [45802, 45809, 45818, 45826, 45827, 45834, 45835, 45858, 45897, 45899, 45906, 45907, 45921, 45930, 45931, 45946, 45947, 45955, 45961, 45969, 45970, 45971, 45979, 45987, 45993, 45994]
def posList : List (Nat × Nat) := [(45803, 2), (45805, 3), (45806, 1), (45807, 1), (45811, 2), (45813, 1), (45814, 1), (45817, 2), (45821, 1), (45822, 1), (45823, 1), (45829, 1), (45830, 1), (45831, 1), (45833, 2), (45838, 1), (45839, 1), (45841, 2), (45842, 2), (45843, 2), (45845, 1), (45849, 2), (45851, 2), (45853, 1), (45854, 1), (45857, 2), (45861, 1), (45862, 1), (45863, 1), (45865, 2), (45866, 2), (45867, 2), (45869, 1), (45870, 1), (45871, 3), (45874, 2), (45877, 1), (45878, 1), (45879, 1), (45881, 2), (45883, 2), (45885, 1), (45886, 1), (45887, 1), (45889, 2), (45890, 2), (45893, 1), (45894, 1), (45895, 1), (45898, 2), (45901, 3), (45902, 1), (45903, 1), (45905, 2), (45910, 1), (45911, 1), (45914, 2), (45915, 2), (45917, 1), (45919, 3), (45922, 2), (45923, 2), (45926, 1), (45929, 2), (45933, 1), (45934, 1), (45935, 1), (45937, 2), (45938, 2), (45939, 2), (45941, 1), (45942, 1), (45943, 1), (45949, 1), (45953, 2), (45957, 1), (45958, 1), (45959, 1), (45965, 1), (45966, 1), (45967, 1), (45973, 1), (45974, 1), (45977, 2), (45978, 2), (45982, 1), (45983, 1), (45985, 2), (45986, 2), (45989, 1), (45991, 1), (45995, 2), (45997, 1), (45998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero230F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos230F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck230F

#print axioms MonskyCheck230F.sel_zero230F
#print axioms MonskyCheck230F.sel_pos230F
