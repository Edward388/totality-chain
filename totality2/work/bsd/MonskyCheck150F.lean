/-
  bsd/MonskyCheck150F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 29801 ≤ n ≤ 30000, the lists of
  bsd/MonskyCheck150, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero150F   s₂(n) = 0 for every n in zeroList
    sel_pos150F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck150F
open MonskyCheck MonskyFast

def zeroList : List Nat := [29803, 29811, 29818, 29819, 29827, 29834, 29842, 29843, 29849, 29851, 29867, 29874, 29882, 29891, 29906, 29914, 29922, 29931, 29937, 29946, 29947, 29955, 29962, 29987, 29994, 29995]
def posList : List (Nat × Nat) := [(29801, 4), (29802, 2), (29805, 1), (29806, 3), (29807, 1), (29809, 2), (29810, 2), (29813, 1), (29814, 3), (29815, 3), (29821, 1), (29822, 1), (29823, 1), (29829, 1), (29830, 1), (29831, 3), (29833, 2), (29837, 1), (29838, 1), (29839, 1), (29845, 1), (29846, 1), (29847, 1), (29854, 1), (29855, 1), (29857, 2), (29858, 2), (29859, 2), (29861, 3), (29863, 1), (29865, 2), (29866, 2), (29869, 1), (29870, 1), (29873, 2), (29877, 1), (29878, 1), (29879, 1), (29881, 2), (29883, 2), (29885, 1), (29886, 1), (29893, 1), (29894, 1), (29895, 1), (29897, 2), (29899, 2), (29901, 1), (29902, 1), (29903, 3), (29905, 2), (29909, 1), (29910, 1), (29911, 1), (29915, 2), (29917, 1), (29918, 3), (29919, 1), (29921, 2), (29923, 2), (29926, 1), (29927, 1), (29930, 2), (29933, 1), (29935, 1), (29938, 2), (29941, 1), (29942, 1), (29945, 2), (29949, 1), (29951, 1), (29953, 2), (29954, 2), (29957, 1), (29958, 3), (29959, 1), (29965, 1), (29966, 1), (29967, 1), (29969, 2), (29971, 2), (29973, 3), (29974, 1), (29977, 2), (29978, 2), (29981, 1), (29982, 1), (29983, 1), (29985, 2), (29986, 2), (29989, 1), (29990, 1), (29991, 1), (29993, 2), (29998, 1), (29999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero150F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos150F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck150F

#print axioms MonskyCheck150F.sel_zero150F
#print axioms MonskyCheck150F.sel_pos150F
