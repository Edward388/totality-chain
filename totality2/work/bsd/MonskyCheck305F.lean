/-
  bsd/MonskyCheck305F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 60801 ≤ n ≤ 61000, the lists of
  bsd/MonskyCheck305, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero305F   s₂(n) = 0 for every n in zeroList
    sel_pos305F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck305F
open MonskyCheck MonskyFast

def zeroList : List Nat := [60802, 60803, 60810, 60811, 60834, 60841, 60843, 60851, 60857, 60859, 60866, 60873, 60882, 60891, 60897, 60899, 60915, 60923, 60929, 60938, 60947, 60954, 60955, 60969, 60978, 60986, 60987]
def posList : List (Nat × Nat) := [(60801, 2), (60805, 3), (60806, 1), (60807, 1), (60814, 1), (60815, 1), (60817, 2), (60818, 2), (60819, 2), (60821, 1), (60823, 3), (60826, 2), (60827, 2), (60829, 1), (60830, 1), (60833, 2), (60837, 1), (60838, 3), (60839, 1), (60842, 2), (60845, 1), (60846, 1), (60847, 3), (60853, 1), (60854, 1), (60855, 1), (60861, 1), (60862, 1), (60865, 2), (60869, 1), (60870, 1), (60871, 1), (60874, 2), (60877, 1), (60878, 1), (60879, 1), (60881, 2), (60883, 2), (60886, 1), (60887, 1), (60889, 2), (60890, 2), (60893, 1), (60895, 1), (60898, 2), (60901, 1), (60902, 1), (60905, 2), (60906, 2), (60909, 1), (60910, 1), (60911, 3), (60913, 2), (60914, 2), (60917, 1), (60918, 1), (60919, 1), (60922, 2), (60926, 3), (60927, 1), (60931, 2), (60933, 1), (60934, 1), (60935, 1), (60937, 2), (60941, 1), (60942, 1), (60943, 1), (60945, 2), (60946, 2), (60949, 1), (60951, 1), (60953, 2), (60958, 1), (60959, 3), (60961, 2), (60962, 2), (60963, 2), (60965, 1), (60967, 1), (60970, 2), (60971, 2), (60973, 1), (60974, 1), (60977, 4), (60981, 1), (60982, 1), (60983, 1), (60985, 2), (60989, 1), (60990, 1), (60991, 1), (60994, 2), (60995, 2), (60997, 3), (60998, 1), (60999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero305F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos305F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck305F

#print axioms MonskyCheck305F.sel_zero305F
#print axioms MonskyCheck305F.sel_pos305F
