/-
  bsd/MonskyCheck180F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 35801 ≤ n ≤ 36000, the lists of
  bsd/MonskyCheck180, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero180F   s₂(n) = 0 for every n in zeroList
    sel_pos180F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck180F
open MonskyCheck MonskyFast

def zeroList : List Nat := [35803, 35810, 35817, 35818, 35834, 35843, 35849, 35851, 35866, 35867, 35891, 35899, 35905, 35906, 35907, 35913, 35914, 35922, 35923, 35929, 35930, 35939, 35947, 35961, 35962, 35963, 35971, 35978, 35979, 35986, 35994, 35995]
def posList : List (Nat × Nat) := [(35801, 2), (35805, 1), (35806, 1), (35807, 1), (35809, 2), (35813, 1), (35814, 1), (35815, 1), (35821, 3), (35822, 1), (35823, 1), (35826, 2), (35827, 2), (35830, 1), (35831, 1), (35833, 2), (35835, 2), (35837, 1), (35839, 1), (35841, 2), (35842, 2), (35845, 1), (35846, 1), (35853, 1), (35854, 1), (35855, 3), (35857, 2), (35858, 2), (35859, 2), (35861, 1), (35862, 1), (35863, 1), (35869, 1), (35870, 1), (35871, 1), (35873, 2), (35877, 1), (35878, 1), (35879, 1), (35881, 2), (35882, 2), (35885, 1), (35886, 1), (35887, 1), (35889, 2), (35890, 2), (35893, 1), (35894, 1), (35895, 1), (35897, 2), (35898, 2), (35902, 1), (35903, 1), (35909, 1), (35911, 1), (35915, 2), (35918, 1), (35921, 2), (35926, 1), (35927, 1), (35931, 2), (35933, 1), (35934, 1), (35935, 1), (35938, 2), (35941, 1), (35942, 1), (35943, 1), (35945, 2), (35949, 1), (35951, 1), (35953, 2), (35954, 2), (35957, 3), (35958, 1), (35959, 1), (35965, 1), (35967, 1), (35969, 2), (35970, 2), (35974, 1), (35977, 2), (35981, 1), (35983, 1), (35985, 2), (35987, 2), (35989, 1), (35990, 1), (35993, 2), (35998, 1), (35999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero180F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos180F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck180F

#print axioms MonskyCheck180F.sel_zero180F
#print axioms MonskyCheck180F.sel_pos180F
