/-
  bsd/MonskyCheck365F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 72801 ≤ n ≤ 73000, the lists of
  bsd/MonskyCheck365, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero365F   s₂(n) = 0 for every n in zeroList
    sel_pos365F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck365F
open MonskyCheck MonskyFast

def zeroList : List Nat := [72803, 72809, 72826, 72827, 72834, 72843, 72851, 72859, 72867, 72883, 72899, 72905, 72907, 72923, 72931, 72938, 72939, 72970, 72971, 72978, 72979, 72985, 72986, 72987, 72993, 72995]
def posList : List (Nat × Nat) := [(72802, 4), (72805, 3), (72806, 3), (72807, 1), (72811, 2), (72813, 1), (72815, 1), (72817, 2), (72818, 2), (72821, 1), (72822, 1), (72823, 1), (72829, 1), (72830, 1), (72831, 1), (72833, 2), (72835, 2), (72838, 1), (72841, 2), (72845, 1), (72847, 3), (72849, 2), (72853, 1), (72854, 3), (72857, 2), (72858, 2), (72861, 1), (72862, 3), (72865, 2), (72866, 2), (72869, 1), (72870, 1), (72871, 1), (72874, 2), (72877, 1), (72878, 1), (72879, 1), (72881, 2), (72885, 1), (72886, 1), (72887, 3), (72889, 2), (72890, 2), (72893, 1), (72894, 1), (72895, 3), (72898, 2), (72901, 1), (72902, 1), (72903, 1), (72906, 2), (72910, 1), (72911, 1), (72913, 2), (72914, 2), (72915, 2), (72917, 1), (72919, 1), (72921, 2), (72926, 3), (72929, 2), (72930, 2), (72933, 1), (72934, 1), (72935, 1), (72937, 2), (72941, 1), (72942, 1), (72943, 1), (72946, 2), (72947, 2), (72949, 1), (72951, 1), (72953, 2), (72955, 2), (72957, 1), (72958, 1), (72959, 1), (72965, 1), (72966, 1), (72967, 1), (72969, 2), (72973, 1), (72974, 1), (72977, 2), (72982, 1), (72983, 1), (72989, 1), (72991, 3), (72994, 2), (72997, 1), (72998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero365F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos365F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck365F

#print axioms MonskyCheck365F.sel_zero365F
#print axioms MonskyCheck365F.sel_pos365F
