/-
  bsd/MonskyCheck120F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 23801 ≤ n ≤ 24000, the lists of
  bsd/MonskyCheck120, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero120F   s₂(n) = 0 for every n in zeroList
    sel_pos120F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck120F
open MonskyCheck MonskyFast

def zeroList : List Nat := [23802, 23803, 23810, 23811, 23817, 23818, 23819, 23827, 23835, 23851, 23866, 23867, 23881, 23882, 23889, 23890, 23898, 23899, 23905, 23914, 23915, 23921, 23923, 23930, 23939, 23947, 23954, 23955, 23962, 23963, 23969, 23971, 23978, 23986]
def posList : List (Nat × Nat) := [(23801, 2), (23806, 1), (23807, 1), (23809, 2), (23813, 1), (23815, 1), (23821, 1), (23822, 1), (23830, 1), (23831, 1), (23833, 2), (23834, 2), (23838, 1), (23839, 3), (23842, 2), (23843, 2), (23845, 1), (23846, 1), (23847, 1), (23849, 2), (23853, 1), (23854, 1), (23855, 1), (23857, 2), (23858, 2), (23861, 1), (23862, 1), (23865, 2), (23869, 1), (23870, 1), (23871, 3), (23873, 2), (23874, 2), (23878, 1), (23879, 1), (23883, 2), (23885, 3), (23887, 1), (23891, 2), (23893, 1), (23894, 1), (23897, 2), (23901, 1), (23902, 1), (23903, 1), (23906, 2), (23907, 2), (23909, 1), (23910, 1), (23911, 1), (23917, 1), (23918, 1), (23919, 1), (23926, 1), (23927, 1), (23929, 2), (23933, 1), (23934, 1), (23935, 1), (23937, 2), (23938, 2), (23941, 3), (23942, 1), (23943, 1), (23945, 2), (23946, 2), (23951, 1), (23953, 4), (23957, 1), (23959, 1), (23965, 1), (23966, 1), (23970, 2), (23973, 1), (23974, 1), (23977, 2), (23979, 2), (23981, 1), (23982, 1), (23983, 1), (23989, 1), (23990, 1), (23991, 1), (23993, 2), (23995, 2), (23997, 1), (23999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero120F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos120F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck120F

#print axioms MonskyCheck120F.sel_zero120F
#print axioms MonskyCheck120F.sel_pos120F
