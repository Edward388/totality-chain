/-
  bsd/MonskyCheck370F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 73801 ≤ n ≤ 74000, the lists of
  bsd/MonskyCheck370, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero370F   s₂(n) = 0 for every n in zeroList
    sel_pos370F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck370F
open MonskyCheck MonskyFast

def zeroList : List Nat := [73801, 73802, 73819, 73833, 73835, 73842, 73851, 73857, 73859, 73865, 73866, 73867, 73874, 73882, 73883, 73891, 73898, 73907, 73914, 73915, 73923, 73930, 73937, 73938, 73939, 73945, 73946, 73955, 73977, 73978, 73986, 73987, 73994, 73995]
def posList : List (Nat × Nat) := [(73803, 2), (73805, 3), (73806, 1), (73807, 3), (73811, 2), (73813, 1), (73814, 1), (73815, 1), (73817, 2), (73821, 1), (73822, 3), (73823, 1), (73826, 2), (73829, 3), (73830, 1), (73831, 3), (73834, 2), (73837, 1), (73838, 1), (73839, 1), (73841, 2), (73846, 1), (73847, 1), (73849, 2), (73855, 1), (73858, 2), (73861, 1), (73862, 1), (73869, 1), (73870, 1), (73871, 1), (73873, 2), (73877, 1), (73878, 1), (73879, 1), (73885, 1), (73886, 1), (73887, 1), (73889, 2), (73893, 1), (73894, 1), (73895, 1), (73897, 2), (73901, 1), (73902, 1), (73903, 3), (73905, 2), (73906, 2), (73909, 1), (73910, 1), (73911, 1), (73913, 2), (73918, 1), (73919, 3), (73921, 2), (73922, 2), (73927, 1), (73929, 2), (73933, 1), (73934, 1), (73942, 1), (73943, 1), (73949, 3), (73951, 1), (73954, 2), (73957, 1), (73958, 1), (73959, 1), (73961, 2), (73963, 2), (73965, 1), (73966, 1), (73967, 3), (73969, 2), (73970, 2), (73973, 1), (73974, 1), (73979, 2), (73981, 1), (73982, 3), (73983, 1), (73985, 2), (73991, 1), (73993, 2), (73999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero370F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos370F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck370F

#print axioms MonskyCheck370F.sel_zero370F
#print axioms MonskyCheck370F.sel_pos370F
