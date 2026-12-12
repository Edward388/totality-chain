/-
  bsd/MonskyCheck1045F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 208801 ≤ n ≤ 209000, the lists of
  bsd/MonskyCheck1045, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1045F   s₂(n) = 0 for every n in zeroList
    sel_pos1045F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1045F
open MonskyCheck MonskyFast

def zeroList : List Nat := [208801, 208802, 208803, 208811, 208819, 208826, 208835, 208842, 208843, 208851, 208857, 208858, 208859, 208883, 208891, 208898, 208905, 208907, 208914, 208915, 208922, 208931, 208939, 208954, 208963, 208970, 208977, 208979, 208986, 208994, 208995]
def posList : List (Nat × Nat) := [(208805, 3), (208806, 1), (208807, 1), (208810, 2), (208813, 1), (208814, 1), (208815, 3), (208817, 4), (208821, 1), (208822, 1), (208823, 3), (208829, 1), (208830, 3), (208831, 1), (208833, 2), (208834, 2), (208837, 1), (208839, 1), (208841, 2), (208847, 3), (208853, 1), (208855, 1), (208861, 1), (208862, 1), (208865, 2), (208866, 2), (208867, 2), (208869, 1), (208870, 1), (208871, 1), (208873, 2), (208874, 2), (208877, 1), (208878, 1), (208879, 1), (208882, 2), (208885, 1), (208886, 1), (208889, 2), (208893, 1), (208894, 1), (208895, 1), (208897, 2), (208901, 1), (208902, 1), (208903, 1), (208906, 2), (208909, 1), (208910, 1), (208911, 1), (208913, 4), (208918, 1), (208919, 1), (208921, 2), (208923, 2), (208927, 1), (208929, 2), (208930, 2), (208933, 1), (208934, 3), (208938, 2), (208941, 1), (208942, 1), (208943, 1), (208945, 2), (208946, 2), (208949, 1), (208951, 1), (208957, 1), (208958, 1), (208959, 1), (208961, 2), (208965, 1), (208966, 3), (208969, 2), (208973, 1), (208974, 1), (208978, 2), (208981, 3), (208982, 1), (208983, 1), (208987, 2), (208990, 1), (208991, 1), (208993, 2), (208997, 1), (208999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1045F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1045F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1045F

#print axioms MonskyCheck1045F.sel_zero1045F
#print axioms MonskyCheck1045F.sel_pos1045F
