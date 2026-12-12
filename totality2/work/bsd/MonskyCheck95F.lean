/-
  bsd/MonskyCheck95F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 18801 ≤ n ≤ 19000, the lists of
  bsd/MonskyCheck95, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero95F   s₂(n) = 0 for every n in zeroList
    sel_pos95F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck95F
open MonskyCheck MonskyFast

def zeroList : List Nat := [18803, 18826, 18827, 18834, 18835, 18841, 18842, 18851, 18858, 18859, 18867, 18874, 18897, 18898, 18899, 18906, 18915, 18922, 18930, 18939, 18947, 18953, 18955, 18961, 18962, 18969, 18971, 18978, 18979, 18986, 18987, 18993]
def posList : List (Nat × Nat) := [(18802, 2), (18805, 3), (18806, 1), (18807, 1), (18809, 2), (18811, 2), (18813, 1), (18814, 3), (18815, 1), (18817, 2), (18821, 1), (18822, 1), (18823, 3), (18829, 1), (18830, 1), (18831, 1), (18833, 2), (18838, 1), (18839, 1), (18843, 2), (18845, 3), (18847, 3), (18849, 2), (18853, 3), (18854, 1), (18857, 2), (18861, 1), (18862, 1), (18863, 1), (18866, 2), (18869, 1), (18870, 1), (18871, 1), (18877, 1), (18878, 1), (18879, 1), (18881, 2), (18883, 2), (18885, 1), (18886, 1), (18887, 1), (18889, 2), (18890, 2), (18893, 1), (18894, 1), (18895, 1), (18901, 3), (18902, 1), (18903, 1), (18905, 2), (18907, 2), (18910, 1), (18911, 1), (18913, 2), (18917, 1), (18919, 1), (18921, 2), (18923, 2), (18926, 1), (18929, 2), (18931, 2), (18933, 1), (18934, 1), (18935, 1), (18937, 2), (18938, 2), (18941, 1), (18942, 1), (18943, 1), (18946, 2), (18949, 1), (18951, 1), (18957, 1), (18958, 1), (18959, 1), (18965, 1), (18966, 1), (18967, 1), (18970, 2), (18973, 1), (18974, 1), (18977, 2), (18982, 1), (18983, 1), (18985, 2), (18989, 1), (18991, 3), (18994, 2), (18995, 2), (18998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero95F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos95F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck95F

#print axioms MonskyCheck95F.sel_zero95F
#print axioms MonskyCheck95F.sel_pos95F
