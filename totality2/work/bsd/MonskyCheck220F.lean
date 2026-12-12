/-
  bsd/MonskyCheck220F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 43801 ≤ n ≤ 44000, the lists of
  bsd/MonskyCheck220, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero220F   s₂(n) = 0 for every n in zeroList
    sel_pos220F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck220F
open MonskyCheck MonskyFast

def zeroList : List Nat := [43809, 43810, 43811, 43817, 43819, 43827, 43842, 43843, 43867, 43881, 43891, 43898, 43899, 43905, 43906, 43914, 43915, 43939, 43946, 43962, 43963, 43970, 43971, 43977, 43985, 43986, 43987, 43994, 43995]
def posList : List (Nat × Nat) := [(43801, 2), (43805, 3), (43807, 3), (43813, 1), (43814, 1), (43815, 1), (43818, 2), (43822, 1), (43823, 1), (43826, 2), (43829, 1), (43831, 1), (43833, 2), (43834, 2), (43835, 2), (43837, 1), (43838, 1), (43841, 2), (43845, 1), (43846, 1), (43847, 1), (43849, 2), (43851, 2), (43853, 1), (43854, 1), (43858, 2), (43859, 2), (43861, 1), (43862, 1), (43863, 1), (43865, 2), (43869, 1), (43870, 3), (43871, 1), (43873, 2), (43874, 2), (43877, 1), (43878, 1), (43879, 1), (43882, 2), (43883, 2), (43885, 1), (43886, 1), (43887, 1), (43889, 2), (43890, 2), (43894, 3), (43895, 1), (43897, 2), (43901, 1), (43903, 1), (43909, 1), (43910, 1), (43913, 2), (43917, 1), (43918, 3), (43919, 1), (43921, 2), (43922, 2), (43926, 3), (43927, 1), (43930, 2), (43931, 2), (43933, 1), (43934, 1), (43935, 1), (43937, 2), (43941, 3), (43942, 1), (43943, 1), (43945, 2), (43949, 1), (43951, 1), (43954, 2), (43955, 2), (43957, 3), (43958, 1), (43959, 1), (43961, 2), (43966, 1), (43967, 1), (43969, 2), (43973, 1), (43978, 2), (43979, 2), (43981, 1), (43982, 1), (43989, 3), (43990, 1), (43991, 1), (43993, 2), (43997, 1), (43998, 1), (43999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero220F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos220F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck220F

#print axioms MonskyCheck220F.sel_zero220F
#print axioms MonskyCheck220F.sel_pos220F
