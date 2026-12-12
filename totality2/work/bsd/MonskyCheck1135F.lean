/-
  bsd/MonskyCheck1135F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 226801 ≤ n ≤ 227000, the lists of
  bsd/MonskyCheck1135, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1135F   s₂(n) = 0 for every n in zeroList
    sel_pos1135F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1135F
open MonskyCheck MonskyFast

def zeroList : List Nat := [226803, 226811, 226819, 226833, 226835, 226841, 226842, 226843, 226851, 226857, 226859, 226866, 226873, 226874, 226889, 226891, 226897, 226905, 226906, 226907, 226914, 226915, 226923, 226929, 226930, 226931, 226938, 226946, 226963, 226970, 226977, 226979, 226985, 226986, 226995]
def posList : List (Nat × Nat) := [(226801, 4), (226802, 2), (226805, 3), (226806, 1), (226807, 1), (226810, 2), (226813, 1), (226814, 3), (226815, 3), (226817, 2), (226822, 1), (226823, 1), (226826, 2), (226829, 1), (226830, 3), (226831, 1), (226834, 2), (226837, 3), (226838, 1), (226839, 1), (226846, 1), (226847, 1), (226849, 4), (226853, 1), (226855, 1), (226858, 2), (226861, 3), (226862, 1), (226867, 2), (226869, 1), (226871, 1), (226877, 1), (226878, 1), (226879, 1), (226882, 4), (226883, 2), (226885, 1), (226886, 1), (226887, 1), (226893, 1), (226894, 3), (226895, 1), (226898, 2), (226901, 1), (226902, 1), (226903, 1), (226909, 1), (226910, 1), (226911, 1), (226913, 2), (226918, 1), (226921, 2), (226922, 2), (226927, 1), (226933, 1), (226934, 1), (226937, 2), (226939, 2), (226942, 1), (226943, 1), (226945, 2), (226947, 2), (226949, 1), (226951, 3), (226954, 2), (226955, 2), (226957, 1), (226958, 1), (226959, 1), (226961, 2), (226965, 1), (226966, 1), (226969, 2), (226973, 1), (226974, 1), (226978, 2), (226982, 1), (226983, 1), (226987, 2), (226990, 1), (226991, 1), (226993, 2), (226994, 2), (226997, 1), (226999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1135F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1135F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1135F

#print axioms MonskyCheck1135F.sel_zero1135F
#print axioms MonskyCheck1135F.sel_pos1135F
