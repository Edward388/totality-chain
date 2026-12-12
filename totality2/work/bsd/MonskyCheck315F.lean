/-
  bsd/MonskyCheck315F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 62801 ≤ n ≤ 63000, the lists of
  bsd/MonskyCheck315, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero315F   s₂(n) = 0 for every n in zeroList
    sel_pos315F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck315F
open MonskyCheck MonskyFast

def zeroList : List Nat := [62803, 62809, 62810, 62817, 62819, 62827, 62833, 62841, 62843, 62851, 62881, 62889, 62890, 62891, 62905, 62906, 62913, 62914, 62915, 62923, 62931, 62938, 62939, 62953, 62954, 62961, 62963, 62971, 62985, 62986, 62987, 62994, 62995]
def posList : List (Nat × Nat) := [(62801, 2), (62805, 1), (62806, 1), (62807, 1), (62813, 1), (62815, 1), (62821, 1), (62822, 1), (62823, 1), (62826, 2), (62830, 1), (62831, 1), (62834, 2), (62835, 2), (62837, 1), (62839, 3), (62842, 2), (62845, 3), (62849, 4), (62853, 1), (62854, 1), (62855, 1), (62857, 2), (62858, 2), (62859, 2), (62861, 1), (62862, 1), (62863, 1), (62869, 1), (62870, 1), (62871, 1), (62873, 2), (62877, 1), (62878, 1), (62879, 1), (62882, 2), (62885, 1), (62886, 1), (62887, 1), (62893, 1), (62894, 1), (62895, 1), (62897, 2), (62898, 2), (62899, 2), (62902, 1), (62903, 1), (62907, 2), (62909, 1), (62911, 1), (62917, 1), (62918, 1), (62921, 2), (62922, 2), (62926, 1), (62927, 1), (62929, 2), (62930, 2), (62933, 1), (62934, 1), (62935, 3), (62941, 3), (62942, 1), (62943, 1), (62945, 2), (62947, 2), (62949, 1), (62957, 1), (62958, 1), (62959, 1), (62962, 2), (62966, 3), (62967, 1), (62969, 2), (62970, 2), (62977, 2), (62978, 2), (62979, 2), (62981, 1), (62983, 1), (62989, 1), (62990, 1), (62993, 2), (62997, 1), (62998, 1), (62999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero315F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos315F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck315F

#print axioms MonskyCheck315F.sel_zero315F
#print axioms MonskyCheck315F.sel_pos315F
