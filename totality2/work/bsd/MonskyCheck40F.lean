/-
  bsd/MonskyCheck40F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 7801 ≤ n ≤ 8000, the lists of
  bsd/MonskyCheck40, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero40F   s₂(n) = 0 for every n in zeroList
    sel_pos40F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck40F
open MonskyCheck MonskyFast

def zeroList : List Nat := [7809, 7810, 7811, 7818, 7826, 7827, 7834, 7835, 7842, 7859, 7867, 7882, 7883, 7890, 7899, 7905, 7906, 7907, 7915, 7923, 7930, 7931, 7945, 7946, 7953, 7955, 7961, 7962, 7963, 7970, 7971, 7977, 7978]
def posList : List (Nat × Nat) := [(7801, 2), (7802, 2), (7805, 1), (7806, 1), (7807, 1), (7813, 3), (7814, 1), (7815, 1), (7817, 2), (7819, 2), (7822, 1), (7823, 1), (7829, 1), (7831, 1), (7833, 2), (7837, 3), (7838, 1), (7841, 2), (7843, 2), (7845, 1), (7846, 1), (7847, 1), (7849, 2), (7851, 2), (7853, 1), (7854, 1), (7855, 1), (7858, 2), (7861, 1), (7862, 1), (7863, 1), (7869, 1), (7870, 1), (7871, 3), (7873, 2), (7874, 2), (7877, 1), (7878, 1), (7879, 1), (7881, 2), (7885, 1), (7886, 1), (7887, 1), (7891, 2), (7894, 1), (7895, 1), (7897, 2), (7898, 2), (7901, 1), (7903, 3), (7909, 1), (7910, 1), (7913, 2), (7914, 2), (7917, 1), (7918, 1), (7919, 1), (7922, 2), (7926, 3), (7927, 1), (7933, 1), (7934, 1), (7937, 2), (7939, 2), (7941, 1), (7949, 1), (7951, 1), (7954, 2), (7957, 3), (7958, 1), (7959, 1), (7966, 3), (7967, 3), (7969, 2), (7973, 1), (7979, 2), (7981, 1), (7982, 1), (7985, 2), (7989, 1), (7990, 1), (7991, 1), (7993, 2), (7994, 2), (7995, 2), (7997, 1), (7998, 1), (7999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero40F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos40F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck40F

#print axioms MonskyCheck40F.sel_zero40F
#print axioms MonskyCheck40F.sel_pos40F
