/-
  bsd/MonskyCheck760F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 151801 ≤ n ≤ 152000, the lists of
  bsd/MonskyCheck760, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero760F   s₂(n) = 0 for every n in zeroList
    sel_pos760F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck760F
open MonskyCheck MonskyFast

def zeroList : List Nat := [151809, 151818, 151833, 151834, 151835, 151842, 151843, 151859, 151865, 151867, 151881, 151882, 151883, 151889, 151890, 151891, 151898, 151899, 151905, 151914, 151915, 151921, 151922, 151923, 151930, 151939, 151946, 151953, 151954, 151962, 151963, 151977, 151978, 151987, 151994, 151995]
def posList : List (Nat × Nat) := [(151801, 2), (151805, 1), (151806, 1), (151807, 1), (151810, 2), (151811, 2), (151813, 1), (151814, 1), (151815, 1), (151817, 2), (151819, 2), (151822, 1), (151826, 2), (151827, 2), (151829, 1), (151831, 1), (151837, 1), (151841, 2), (151845, 1), (151846, 1), (151847, 1), (151849, 2), (151853, 1), (151854, 1), (151858, 2), (151861, 3), (151862, 1), (151863, 1), (151869, 1), (151870, 1), (151871, 1), (151873, 2), (151874, 2), (151877, 1), (151878, 1), (151879, 1), (151885, 3), (151886, 1), (151887, 1), (151894, 1), (151895, 1), (151897, 2), (151901, 1), (151903, 1), (151906, 2), (151907, 2), (151909, 1), (151910, 1), (151913, 4), (151917, 1), (151918, 1), (151919, 1), (151926, 3), (151927, 1), (151933, 1), (151934, 1), (151935, 1), (151937, 2), (151941, 1), (151942, 1), (151943, 1), (151945, 2), (151951, 3), (151955, 2), (151957, 1), (151958, 1), (151961, 2), (151966, 1), (151967, 1), (151969, 2), (151970, 2), (151971, 2), (151973, 1), (151979, 2), (151982, 1), (151985, 2), (151986, 2), (151989, 1), (151990, 1), (151991, 1), (151993, 2), (151997, 3), (151999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero760F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos760F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck760F

#print axioms MonskyCheck760F.sel_zero760F
#print axioms MonskyCheck760F.sel_pos760F
