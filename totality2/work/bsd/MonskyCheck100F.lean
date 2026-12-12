/-
  bsd/MonskyCheck100F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 19801 ≤ n ≤ 20000, the lists of
  bsd/MonskyCheck100, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero100F   s₂(n) = 0 for every n in zeroList
    sel_pos100F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck100F
open MonskyCheck MonskyFast

def zeroList : List Nat := [19802, 19803, 19811, 19819, 19833, 19834, 19835, 19842, 19843, 19851, 19857, 19867, 19874, 19882, 19883, 19891, 19898, 19905, 19906, 19914, 19921, 19923, 19929, 19930, 19938, 19946, 19954, 19955, 19963, 19969, 19970, 19977, 19978, 19979, 19985, 19986, 19994]
def posList : List (Nat × Nat) := [(19801, 2), (19805, 1), (19806, 1), (19807, 1), (19810, 2), (19813, 1), (19814, 1), (19815, 3), (19817, 2), (19821, 1), (19822, 1), (19823, 1), (19826, 2), (19829, 1), (19830, 1), (19831, 1), (19837, 1), (19838, 1), (19839, 1), (19841, 2), (19846, 1), (19847, 3), (19849, 2), (19853, 1), (19858, 2), (19859, 2), (19861, 1), (19862, 1), (19865, 2), (19866, 2), (19869, 1), (19870, 1), (19871, 1), (19873, 2), (19877, 1), (19878, 3), (19879, 1), (19885, 1), (19886, 1), (19887, 1), (19889, 2), (19893, 1), (19895, 1), (19897, 2), (19901, 1), (19902, 1), (19903, 1), (19907, 2), (19909, 1), (19910, 1), (19911, 1), (19913, 2), (19915, 2), (19918, 1), (19919, 1), (19922, 2), (19927, 1), (19931, 2), (19933, 1), (19934, 1), (19937, 2), (19939, 2), (19945, 2), (19947, 2), (19949, 1), (19951, 1), (19957, 1), (19958, 3), (19959, 1), (19961, 2), (19966, 1), (19967, 3), (19973, 1), (19974, 1), (19981, 3), (19982, 3), (19983, 1), (19987, 2), (19990, 1), (19991, 1), (19993, 2), (19995, 2), (19997, 1), (19999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero100F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos100F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck100F

#print axioms MonskyCheck100F.sel_zero100F
#print axioms MonskyCheck100F.sel_pos100F
