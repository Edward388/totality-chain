/-
  bsd/MonskyCheck355F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 70801 ≤ n ≤ 71000, the lists of
  bsd/MonskyCheck355, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero355F   s₂(n) = 0 for every n in zeroList
    sel_pos355F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck355F
open MonskyCheck MonskyFast

def zeroList : List Nat := [70809, 70810, 70818, 70826, 70827, 70833, 70834, 70835, 70843, 70851, 70867, 70874, 70881, 70883, 70890, 70891, 70899, 70914, 70922, 70945, 70946, 70955, 70961, 70962, 70963, 70971, 70979, 70987, 70994, 70995]
def posList : List (Nat × Nat) := [(70801, 2), (70802, 2), (70806, 1), (70807, 1), (70813, 1), (70814, 1), (70815, 1), (70817, 2), (70819, 2), (70822, 3), (70823, 1), (70829, 1), (70831, 1), (70837, 1), (70838, 1), (70841, 2), (70842, 2), (70845, 1), (70846, 1), (70847, 1), (70849, 2), (70853, 1), (70855, 1), (70858, 2), (70859, 2), (70861, 1), (70862, 1), (70863, 1), (70865, 2), (70869, 1), (70870, 1), (70871, 1), (70873, 2), (70877, 1), (70878, 1), (70879, 1), (70882, 2), (70885, 1), (70887, 1), (70889, 2), (70894, 1), (70895, 1), (70897, 2), (70898, 2), (70901, 1), (70905, 2), (70907, 2), (70909, 1), (70910, 1), (70913, 2), (70915, 2), (70917, 1), (70918, 1), (70919, 1), (70921, 2), (70923, 2), (70926, 1), (70927, 1), (70930, 2), (70931, 2), (70933, 3), (70934, 1), (70935, 3), (70937, 2), (70939, 2), (70941, 3), (70942, 1), (70943, 1), (70949, 1), (70951, 1), (70953, 2), (70954, 2), (70957, 1), (70958, 3), (70959, 3), (70966, 3), (70967, 1), (70969, 2), (70970, 2), (70973, 1), (70977, 2), (70978, 2), (70981, 1), (70982, 1), (70985, 2), (70986, 2), (70989, 1), (70990, 1), (70991, 1), (70993, 2), (70997, 1), (70998, 3), (70999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero355F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos355F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck355F

#print axioms MonskyCheck355F.sel_zero355F
#print axioms MonskyCheck355F.sel_pos355F
