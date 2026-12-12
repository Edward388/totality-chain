/-
  bsd/MonskyCheck475F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 94801 ≤ n ≤ 95000, the lists of
  bsd/MonskyCheck475, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero475F   s₂(n) = 0 for every n in zeroList
    sel_pos475F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck475F
open MonskyCheck MonskyFast

def zeroList : List Nat := [94802, 94803, 94810, 94811, 94818, 94819, 94843, 94867, 94874, 94881, 94883, 94890, 94891, 94897, 94906, 94907, 94915, 94922, 94929, 94937, 94938, 94939, 94946, 94947, 94953, 94954, 94955, 94970]
def posList : List (Nat × Nat) := [(94801, 2), (94805, 1), (94807, 1), (94813, 1), (94814, 1), (94817, 2), (94821, 1), (94822, 1), (94823, 1), (94826, 2), (94827, 2), (94829, 1), (94830, 1), (94831, 1), (94834, 2), (94835, 2), (94837, 1), (94838, 1), (94839, 1), (94841, 2), (94845, 1), (94846, 1), (94847, 1), (94849, 2), (94853, 1), (94854, 1), (94855, 1), (94857, 2), (94858, 2), (94859, 2), (94861, 3), (94862, 1), (94863, 1), (94865, 2), (94866, 2), (94870, 1), (94871, 3), (94873, 2), (94877, 1), (94879, 3), (94882, 2), (94885, 1), (94886, 1), (94889, 2), (94893, 1), (94894, 1), (94895, 1), (94898, 2), (94899, 2), (94901, 1), (94902, 3), (94903, 1), (94909, 1), (94910, 1), (94911, 1), (94917, 1), (94918, 1), (94919, 1), (94921, 2), (94926, 1), (94927, 3), (94930, 2), (94931, 2), (94933, 1), (94934, 1), (94935, 1), (94942, 1), (94945, 2), (94949, 1), (94951, 1), (94957, 3), (94958, 1), (94961, 2), (94963, 4), (94965, 1), (94966, 1), (94967, 3), (94969, 2), (94971, 2), (94973, 1), (94974, 1), (94979, 2), (94981, 1), (94982, 1), (94983, 1), (94989, 1), (94990, 1), (94991, 1), (94993, 2), (94994, 2), (94997, 1), (94998, 1), (94999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero475F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos475F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck475F

#print axioms MonskyCheck475F.sel_zero475F
#print axioms MonskyCheck475F.sel_pos475F
