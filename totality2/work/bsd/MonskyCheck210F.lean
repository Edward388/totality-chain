/-
  bsd/MonskyCheck210F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 41801 ≤ n ≤ 42000, the lists of
  bsd/MonskyCheck210, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero210F   s₂(n) = 0 for every n in zeroList
    sel_pos210F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck210F
open MonskyCheck MonskyFast

def zeroList : List Nat := [41802, 41803, 41817, 41826, 41827, 41833, 41835, 41843, 41851, 41857, 41867, 41882, 41889, 41890, 41891, 41899, 41914, 41915, 41921, 41930, 41938, 41946, 41947, 41954, 41955, 41961, 41962, 41963, 41970, 41995]
def posList : List (Nat × Nat) := [(41801, 2), (41806, 1), (41807, 3), (41809, 2), (41810, 2), (41811, 2), (41813, 1), (41815, 1), (41818, 2), (41819, 2), (41821, 1), (41822, 1), (41829, 1), (41830, 3), (41831, 1), (41834, 2), (41837, 1), (41838, 1), (41839, 1), (41842, 2), (41845, 3), (41847, 1), (41849, 2), (41853, 1), (41854, 1), (41855, 1), (41858, 2), (41861, 3), (41862, 1), (41863, 1), (41865, 2), (41869, 3), (41870, 1), (41871, 1), (41873, 2), (41874, 2), (41878, 1), (41879, 1), (41881, 4), (41883, 2), (41885, 1), (41887, 1), (41893, 1), (41894, 1), (41897, 2), (41898, 2), (41901, 1), (41902, 1), (41903, 1), (41906, 2), (41907, 2), (41909, 1), (41910, 1), (41911, 1), (41917, 1), (41918, 1), (41919, 1), (41923, 4), (41926, 1), (41927, 1), (41929, 2), (41933, 1), (41934, 3), (41935, 1), (41937, 2), (41939, 2), (41941, 1), (41942, 1), (41943, 3), (41945, 2), (41951, 1), (41953, 2), (41957, 1), (41959, 1), (41965, 1), (41966, 1), (41969, 2), (41973, 1), (41974, 1), (41977, 2), (41978, 2), (41979, 2), (41981, 1), (41982, 1), (41983, 1), (41986, 2), (41989, 1), (41990, 1), (41991, 1), (41997, 1), (41998, 1), (41999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero210F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos210F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck210F

#print axioms MonskyCheck210F.sel_zero210F
#print axioms MonskyCheck210F.sel_pos210F
