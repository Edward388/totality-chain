/-
  bsd/MonskyCheck410F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 81801 ≤ n ≤ 82000, the lists of
  bsd/MonskyCheck410, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero410F   s₂(n) = 0 for every n in zeroList
    sel_pos410F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck410F
open MonskyCheck MonskyFast

def zeroList : List Nat := [81802, 81803, 81809, 81811, 81818, 81826, 81833, 81835, 81843, 81849, 81865, 81866, 81867, 81883, 81897, 81898, 81899, 81906, 81914, 81915, 81923, 81930, 81931, 81938, 81946, 81955, 81961, 81962, 81969, 81970, 81971, 81979, 81985, 81987, 81993, 81994]
def posList : List (Nat × Nat) := [(81805, 3), (81806, 1), (81807, 1), (81813, 1), (81814, 3), (81815, 1), (81817, 2), (81821, 3), (81822, 1), (81823, 1), (81827, 2), (81829, 1), (81831, 1), (81834, 2), (81838, 1), (81839, 1), (81841, 2), (81842, 2), (81845, 3), (81847, 1), (81851, 2), (81853, 1), (81854, 1), (81857, 2), (81858, 2), (81859, 2), (81861, 1), (81863, 1), (81869, 1), (81870, 1), (81871, 1), (81874, 2), (81877, 1), (81878, 1), (81881, 2), (81885, 1), (81886, 3), (81887, 1), (81889, 2), (81890, 2), (81893, 1), (81894, 1), (81895, 3), (81901, 1), (81902, 3), (81903, 1), (81905, 2), (81907, 2), (81910, 1), (81911, 1), (81913, 2), (81919, 1), (81921, 2), (81922, 2), (81926, 1), (81929, 2), (81933, 1), (81934, 3), (81935, 1), (81937, 2), (81939, 2), (81941, 1), (81942, 1), (81943, 1), (81949, 1), (81951, 1), (81953, 2), (81957, 1), (81958, 1), (81959, 3), (81966, 1), (81967, 1), (81973, 1), (81974, 1), (81978, 2), (81982, 1), (81983, 3), (81986, 2), (81989, 1), (81991, 1), (81997, 1), (81998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero410F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos410F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck410F

#print axioms MonskyCheck410F.sel_zero410F
#print axioms MonskyCheck410F.sel_pos410F
