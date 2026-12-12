/-
  bsd/MonskyCheck5.lean — T39 cycle 187: Monsky's 2-Selmer matrix for squarefree 801 ≤ n ≤ 1000, by rfl.
  s₂(n) = 0 for 32 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 87 values
  as listed. Agreement with the computed ranks (rank ≤ s₂, rank ≡ s₂ mod 2): BSD_LOG cycle 187.
-/
import bsd.MonskyCheck

namespace MonskyCheck5
open MonskyCheck

def zeroList : List Nat := [803, 811, 817, 826, 827, 834, 835, 842, 843, 849, 851, 858, 859, 874, 883, 899, 906, 907, 913, 921, 922, 923, 930, 946, 947, 962, 969, 970, 971, 978, 986, 993]
def posList : List (Nat × Nat) := [(802, 2), (805, 1), (806, 1), (807, 1), (809, 2), (813, 1), (814, 1), (815, 1), (818, 2), (821, 1), (822, 1), (823, 1), (829, 1), (830, 1), (831, 1), (838, 1), (839, 1), (853, 1), (854, 1), (857, 2), (861, 1), (862, 1), (863, 1), (865, 2), (866, 2), (869, 1), (870, 1), (871, 1), (877, 1), (878, 1), (879, 1), (881, 2), (885, 1), (886, 1), (887, 1), (889, 2), (890, 2), (893, 1), (894, 1), (895, 1), (897, 2), (898, 2), (901, 3), (902, 1), (903, 1), (905, 2), (910, 1), (911, 1), (914, 2), (915, 2), (917, 1), (919, 1), (926, 1), (929, 2), (933, 1), (934, 1), (935, 1), (937, 2), (938, 2), (939, 2), (941, 1), (942, 1), (943, 3), (949, 1), (951, 1), (953, 2), (955, 2), (957, 1), (958, 1), (959, 3), (965, 1), (966, 1), (967, 1), (973, 1), (974, 1), (977, 2), (979, 2), (982, 1), (983, 1), (985, 2), (987, 2), (989, 1), (991, 1), (994, 2), (995, 2), (997, 1), (998, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero5 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos5 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck5

#print axioms MonskyCheck5.sel_zero5
#print axioms MonskyCheck5.sel_pos5
