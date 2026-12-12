/-
  bsd/MonskyCheck185F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 36801 ≤ n ≤ 37000, the lists of
  bsd/MonskyCheck185, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero185F   s₂(n) = 0 for every n in zeroList
    sel_pos185F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck185F
open MonskyCheck MonskyFast

def zeroList : List Nat := [36803, 36811, 36817, 36826, 36834, 36835, 36843, 36849, 36859, 36898, 36899, 36906, 36907, 36915, 36922, 36923, 36930, 36931, 36937, 36938, 36947, 36969, 36970, 36971, 36978, 36979, 36986, 36987, 36993, 36994]
def posList : List (Nat × Nat) := [(36802, 2), (36805, 1), (36806, 3), (36807, 1), (36809, 2), (36813, 1), (36814, 1), (36815, 1), (36818, 4), (36821, 1), (36823, 1), (36827, 2), (36829, 3), (36830, 1), (36831, 1), (36833, 2), (36838, 3), (36839, 1), (36841, 2), (36845, 3), (36847, 1), (36851, 2), (36853, 1), (36854, 1), (36857, 2), (36858, 2), (36861, 1), (36862, 3), (36863, 3), (36865, 2), (36866, 2), (36867, 2), (36869, 1), (36870, 1), (36871, 1), (36874, 2), (36877, 1), (36878, 1), (36879, 1), (36881, 2), (36883, 2), (36885, 1), (36886, 1), (36887, 1), (36889, 2), (36890, 2), (36893, 1), (36894, 1), (36895, 1), (36901, 1), (36902, 1), (36903, 1), (36910, 1), (36911, 3), (36913, 2), (36914, 2), (36917, 1), (36919, 1), (36921, 2), (36926, 1), (36929, 2), (36933, 1), (36934, 1), (36935, 1), (36939, 2), (36941, 1), (36942, 1), (36943, 1), (36949, 1), (36951, 1), (36953, 2), (36955, 2), (36957, 1), (36958, 3), (36959, 1), (36961, 2), (36962, 2), (36965, 1), (36966, 1), (36967, 1), (36973, 1), (36974, 1), (36977, 2), (36983, 1), (36985, 4), (36989, 1), (36991, 3), (36997, 1), (36998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero185F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos185F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck185F

#print axioms MonskyCheck185F.sel_zero185F
#print axioms MonskyCheck185F.sel_pos185F
