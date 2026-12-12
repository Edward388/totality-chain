/-
  bsd/MonskyCheck145F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 28801 ≤ n ≤ 29000, the lists of
  bsd/MonskyCheck145, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero145F   s₂(n) = 0 for every n in zeroList
    sel_pos145F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck145F
open MonskyCheck MonskyFast

def zeroList : List Nat := [28801, 28810, 28834, 28842, 28843, 28851, 28857, 28859, 28865, 28867, 28874, 28906, 28915, 28922, 28923, 28929, 28930, 28931, 28937, 28939, 28945, 28969, 28970, 28977, 28979, 28985, 28986, 28987, 28994, 28995]
def posList : List (Nat × Nat) := [(28802, 2), (28803, 2), (28805, 1), (28806, 3), (28807, 1), (28811, 2), (28813, 1), (28814, 1), (28815, 3), (28817, 2), (28819, 2), (28821, 1), (28822, 1), (28823, 1), (28826, 2), (28829, 1), (28831, 1), (28833, 2), (28835, 2), (28837, 1), (28838, 1), (28839, 1), (28841, 2), (28846, 1), (28847, 1), (28849, 2), (28853, 1), (28855, 3), (28858, 2), (28862, 1), (28866, 2), (28869, 1), (28870, 1), (28871, 1), (28873, 2), (28877, 1), (28878, 1), (28879, 1), (28882, 2), (28883, 2), (28885, 1), (28886, 1), (28887, 1), (28889, 2), (28891, 2), (28893, 1), (28894, 1), (28895, 1), (28897, 2), (28898, 2), (28901, 1), (28902, 1), (28903, 1), (28905, 2), (28907, 2), (28909, 1), (28911, 1), (28913, 2), (28914, 2), (28918, 3), (28921, 2), (28927, 1), (28933, 1), (28934, 1), (28938, 2), (28941, 1), (28942, 1), (28943, 1), (28946, 4), (28947, 2), (28949, 1), (28951, 1), (28954, 2), (28955, 2), (28957, 1), (28958, 1), (28961, 2), (28963, 2), (28965, 1), (28966, 1), (28967, 1), (28973, 1), (28974, 1), (28978, 2), (28981, 3), (28982, 3), (28983, 1), (28990, 1), (28991, 1), (28993, 2), (28997, 1), (28999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero145F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos145F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck145F

#print axioms MonskyCheck145F.sel_zero145F
#print axioms MonskyCheck145F.sel_pos145F
