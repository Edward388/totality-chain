/-
  bsd/MonskyCheck35F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 6801 ≤ n ≤ 7000, the lists of
  bsd/MonskyCheck35, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero35F   s₂(n) = 0 for every n in zeroList
    sel_pos35F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck35F
open MonskyCheck MonskyFast

def zeroList : List Nat := [6801, 6802, 6803, 6809, 6810, 6819, 6826, 6827, 6834, 6835, 6842, 6851, 6873, 6883, 6891, 6899, 6907, 6915, 6922, 6938, 6945, 6947, 6954, 6955, 6970, 6971, 6978, 6979, 6985, 6987, 6994]
def posList : List (Nat × Nat) := [(6805, 3), (6806, 3), (6807, 1), (6814, 1), (6815, 1), (6817, 2), (6818, 2), (6821, 1), (6823, 1), (6829, 1), (6830, 1), (6833, 2), (6837, 1), (6838, 1), (6839, 3), (6841, 2), (6843, 2), (6846, 1), (6847, 1), (6853, 1), (6854, 1), (6855, 1), (6857, 2), (6861, 1), (6862, 1), (6863, 1), (6865, 2), (6866, 2), (6869, 1), (6870, 1), (6871, 1), (6874, 2), (6878, 1), (6879, 1), (6881, 2), (6882, 2), (6886, 3), (6887, 1), (6890, 2), (6893, 3), (6895, 1), (6898, 2), (6901, 1), (6902, 1), (6905, 2), (6906, 2), (6910, 1), (6911, 1), (6913, 2), (6914, 2), (6917, 1), (6918, 3), (6919, 1), (6923, 2), (6926, 1), (6927, 1), (6931, 2), (6933, 1), (6934, 1), (6935, 1), (6937, 2), (6941, 1), (6942, 1), (6943, 1), (6946, 2), (6949, 1), (6951, 1), (6953, 4), (6959, 1), (6961, 2), (6963, 2), (6965, 1), (6967, 1), (6969, 2), (6973, 1), (6974, 1), (6977, 2), (6981, 1), (6982, 1), (6983, 1), (6986, 2), (6989, 3), (6990, 1), (6991, 1), (6995, 2), (6997, 1), (6998, 1), (6999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero35F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos35F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck35F

#print axioms MonskyCheck35F.sel_zero35F
#print axioms MonskyCheck35F.sel_pos35F
