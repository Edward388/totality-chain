/-
  bsd/MonskyCheck870F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 173801 ≤ n ≤ 174000, the lists of
  bsd/MonskyCheck870, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero870F   s₂(n) = 0 for every n in zeroList
    sel_pos870F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck870F
open MonskyCheck MonskyFast

def zeroList : List Nat := [173802, 173809, 173811, 173818, 173819, 173827, 173833, 173834, 173841, 173843, 173851, 173867, 173874, 173883, 173890, 173891, 173899, 173913, 173914, 173915, 173923, 173930, 173931, 173937, 173946, 173947, 173954, 173955, 173962, 173985, 173987, 173995]
def posList : List (Nat × Nat) := [(173801, 2), (173805, 1), (173807, 1), (173810, 2), (173813, 1), (173814, 1), (173815, 1), (173821, 3), (173822, 1), (173823, 1), (173829, 1), (173830, 1), (173831, 1), (173837, 1), (173838, 1), (173839, 1), (173842, 4), (173845, 1), (173846, 1), (173847, 1), (173849, 2), (173854, 1), (173855, 1), (173857, 2), (173858, 2), (173859, 2), (173861, 1), (173865, 2), (173866, 2), (173869, 1), (173870, 1), (173873, 2), (173878, 1), (173879, 1), (173881, 4), (173882, 2), (173885, 1), (173886, 3), (173887, 1), (173893, 1), (173894, 1), (173895, 1), (173897, 2), (173902, 1), (173903, 1), (173905, 2), (173906, 4), (173909, 1), (173910, 1), (173911, 1), (173917, 1), (173918, 1), (173919, 1), (173921, 2), (173922, 2), (173926, 1), (173927, 1), (173929, 2), (173933, 1), (173935, 3), (173938, 2), (173939, 2), (173942, 1), (173945, 2), (173949, 1), (173951, 1), (173953, 2), (173957, 1), (173958, 1), (173959, 1), (173963, 2), (173965, 1), (173966, 1), (173967, 1), (173969, 2), (173971, 2), (173973, 1), (173974, 1), (173977, 2), (173981, 1), (173982, 1), (173983, 1), (173986, 2), (173989, 1), (173990, 1), (173991, 1), (173993, 2), (173994, 2)]

set_option maxRecDepth 100000 in
theorem sel_zero870F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos870F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck870F

#print axioms MonskyCheck870F.sel_zero870F
#print axioms MonskyCheck870F.sel_pos870F
