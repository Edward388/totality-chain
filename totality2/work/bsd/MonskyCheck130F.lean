/-
  bsd/MonskyCheck130F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 25801 ≤ n ≤ 26000, the lists of
  bsd/MonskyCheck130, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero130F   s₂(n) = 0 for every n in zeroList
    sel_pos130F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck130F
open MonskyCheck MonskyFast

def zeroList : List Nat := [25802, 25810, 25817, 25819, 25826, 25827, 25833, 25834, 25835, 25842, 25843, 25859, 25865, 25867, 25881, 25882, 25890, 25891, 25897, 25898, 25905, 25907, 25914, 25922, 25930, 25931, 25939, 25946, 25954, 25962, 25963, 25977, 25986, 25994, 25995]
def posList : List (Nat × Nat) := [(25801, 2), (25805, 1), (25806, 1), (25807, 1), (25809, 2), (25811, 2), (25813, 1), (25814, 1), (25815, 1), (25818, 2), (25822, 1), (25829, 1), (25831, 1), (25837, 1), (25838, 1), (25841, 2), (25845, 1), (25846, 1), (25847, 1), (25849, 2), (25851, 2), (25853, 1), (25854, 1), (25855, 1), (25858, 2), (25861, 1), (25862, 3), (25863, 1), (25869, 1), (25870, 1), (25871, 3), (25873, 2), (25874, 4), (25877, 1), (25878, 1), (25879, 3), (25883, 2), (25885, 1), (25887, 1), (25889, 2), (25895, 1), (25899, 2), (25901, 1), (25903, 1), (25906, 2), (25909, 3), (25910, 1), (25913, 2), (25915, 2), (25917, 1), (25918, 1), (25919, 1), (25923, 2), (25926, 1), (25927, 1), (25933, 1), (25934, 1), (25935, 1), (25937, 2), (25941, 1), (25942, 1), (25943, 1), (25945, 2), (25949, 1), (25951, 1), (25953, 2), (25955, 2), (25957, 1), (25958, 1), (25959, 1), (25961, 2), (25966, 1), (25967, 3), (25969, 2), (25971, 2), (25973, 1), (25978, 2), (25979, 2), (25981, 1), (25982, 1), (25985, 2), (25987, 2), (25989, 1), (25990, 1), (25991, 3), (25993, 2), (25997, 1), (25998, 1), (25999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero130F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos130F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck130F

#print axioms MonskyCheck130F.sel_zero130F
#print axioms MonskyCheck130F.sel_pos130F
