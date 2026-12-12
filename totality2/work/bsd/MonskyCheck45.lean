/-
  bsd/MonskyCheck45.lean — T39 cycle 381 (goal G102): Monsky's 2-Selmer matrix for squarefree 8801 ≤ n ≤ 9000, by rfl.
  s₂(n) = 0 for 29 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 89 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck45
open MonskyCheck

def zeroList : List Nat := [8803, 8817, 8819, 8826, 8827, 8842, 8843, 8851, 8858, 8867, 8873, 8881, 8889, 8898, 8899, 8907, 8913, 8915, 8921, 8923, 8938, 8939, 8947, 8963, 8971, 8986, 8987, 8994, 8995]
def posList : List (Nat × Nat) := [(8801, 2), (8805, 1), (8806, 1), (8807, 1), (8809, 2), (8810, 2), (8813, 1), (8814, 1), (8815, 3), (8818, 2), (8821, 1), (8822, 3), (8823, 1), (8830, 1), (8831, 1), (8834, 2), (8835, 2), (8837, 1), (8839, 1), (8841, 2), (8845, 3), (8846, 1), (8849, 2), (8853, 1), (8854, 3), (8855, 1), (8857, 2), (8859, 2), (8861, 1), (8862, 1), (8863, 1), (8866, 2), (8870, 1), (8871, 1), (8877, 1), (8878, 3), (8879, 1), (8882, 2), (8885, 1), (8886, 1), (8887, 1), (8890, 2), (8891, 2), (8893, 1), (8894, 1), (8895, 1), (8897, 2), (8902, 1), (8903, 1), (8905, 2), (8906, 2), (8909, 1), (8911, 1), (8914, 2), (8917, 1), (8922, 2), (8926, 1), (8927, 1), (8929, 2), (8930, 2), (8931, 2), (8933, 1), (8934, 3), (8935, 1), (8941, 1), (8942, 3), (8943, 1), (8945, 2), (8949, 1), (8951, 1), (8953, 2), (8958, 1), (8961, 2), (8962, 2), (8965, 1), (8966, 1), (8969, 2), (8970, 2), (8974, 3), (8977, 2), (8979, 2), (8981, 1), (8983, 1), (8985, 2), (8989, 1), (8990, 1), (8997, 1), (8998, 1), (8999, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero45 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos45 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck45

#print axioms MonskyCheck45.sel_zero45
#print axioms MonskyCheck45.sel_pos45
