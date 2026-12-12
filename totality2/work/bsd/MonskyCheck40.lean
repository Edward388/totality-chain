/-
  bsd/MonskyCheck40.lean — T39 cycle 376 (goal G97): Monsky's 2-Selmer matrix for squarefree 7801 ≤ n ≤ 8000, by rfl.
  s₂(n) = 0 for 33 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 88 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck40
open MonskyCheck

def zeroList : List Nat := [7809, 7810, 7811, 7818, 7826, 7827, 7834, 7835, 7842, 7859, 7867, 7882, 7883, 7890, 7899, 7905, 7906, 7907, 7915, 7923, 7930, 7931, 7945, 7946, 7953, 7955, 7961, 7962, 7963, 7970, 7971, 7977, 7978]
def posList : List (Nat × Nat) := [(7801, 2), (7802, 2), (7805, 1), (7806, 1), (7807, 1), (7813, 3), (7814, 1), (7815, 1), (7817, 2), (7819, 2), (7822, 1), (7823, 1), (7829, 1), (7831, 1), (7833, 2), (7837, 3), (7838, 1), (7841, 2), (7843, 2), (7845, 1), (7846, 1), (7847, 1), (7849, 2), (7851, 2), (7853, 1), (7854, 1), (7855, 1), (7858, 2), (7861, 1), (7862, 1), (7863, 1), (7869, 1), (7870, 1), (7871, 3), (7873, 2), (7874, 2), (7877, 1), (7878, 1), (7879, 1), (7881, 2), (7885, 1), (7886, 1), (7887, 1), (7891, 2), (7894, 1), (7895, 1), (7897, 2), (7898, 2), (7901, 1), (7903, 3), (7909, 1), (7910, 1), (7913, 2), (7914, 2), (7917, 1), (7918, 1), (7919, 1), (7922, 2), (7926, 3), (7927, 1), (7933, 1), (7934, 1), (7937, 2), (7939, 2), (7941, 1), (7949, 1), (7951, 1), (7954, 2), (7957, 3), (7958, 1), (7959, 1), (7966, 3), (7967, 3), (7969, 2), (7973, 1), (7979, 2), (7981, 1), (7982, 1), (7985, 2), (7989, 1), (7990, 1), (7991, 1), (7993, 2), (7994, 2), (7995, 2), (7997, 1), (7998, 1), (7999, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero40 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos40 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck40

#print axioms MonskyCheck40.sel_zero40
#print axioms MonskyCheck40.sel_pos40
