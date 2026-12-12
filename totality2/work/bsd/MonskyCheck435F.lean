/-
  bsd/MonskyCheck435F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 86801 ≤ n ≤ 87000, the lists of
  bsd/MonskyCheck435, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero435F   s₂(n) = 0 for every n in zeroList
    sel_pos435F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck435F
open MonskyCheck MonskyFast

def zeroList : List Nat := [86802, 86811, 86817, 86818, 86819, 86826, 86834, 86843, 86851, 86858, 86874, 86881, 86883, 86889, 86898, 86906, 86907, 86915, 86923, 86930, 86937, 86938, 86939, 86947, 86971, 86977, 86978, 86987, 86995]
def posList : List (Nat × Nat) := [(86801, 2), (86803, 2), (86806, 1), (86807, 3), (86809, 2), (86810, 2), (86813, 1), (86815, 1), (86821, 1), (86822, 1), (86827, 2), (86829, 1), (86830, 1), (86831, 1), (86833, 2), (86835, 2), (86837, 1), (86838, 1), (86839, 1), (86842, 2), (86845, 1), (86846, 1), (86847, 1), (86849, 2), (86853, 3), (86854, 1), (86855, 1), (86857, 2), (86861, 1), (86862, 1), (86863, 1), (86865, 2), (86867, 2), (86869, 1), (86870, 3), (86871, 1), (86873, 2), (86879, 1), (86882, 2), (86885, 1), (86887, 1), (86890, 2), (86891, 2), (86893, 1), (86894, 3), (86897, 4), (86899, 2), (86901, 1), (86902, 1), (86905, 2), (86909, 1), (86910, 1), (86911, 1), (86914, 2), (86917, 1), (86918, 1), (86919, 1), (86921, 4), (86927, 1), (86929, 2), (86933, 1), (86934, 1), (86935, 1), (86941, 1), (86942, 1), (86943, 3), (86945, 2), (86946, 2), (86951, 1), (86953, 4), (86954, 2), (86955, 2), (86957, 1), (86959, 1), (86961, 2), (86962, 2), (86963, 2), (86965, 1), (86966, 1), (86969, 2), (86970, 2), (86973, 1), (86974, 1), (86979, 2), (86981, 1), (86982, 1), (86983, 1), (86986, 2), (86990, 1), (86991, 1), (86993, 2), (86997, 1), (86998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero435F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos435F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck435F

#print axioms MonskyCheck435F.sel_zero435F
#print axioms MonskyCheck435F.sel_pos435F
