/-
  bsd/MonskyCheck460F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 91801 ≤ n ≤ 92000, the lists of
  bsd/MonskyCheck460, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero460F   s₂(n) = 0 for every n in zeroList
    sel_pos460F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck460F
open MonskyCheck MonskyFast

def zeroList : List Nat := [91810, 91811, 91817, 91819, 91833, 91834, 91835, 91842, 91858, 91859, 91865, 91866, 91867, 91891, 91898, 91913, 91914, 91922, 91929, 91939, 91946, 91955, 91963, 91978, 91979, 91986, 91987, 91993, 91994, 91995]
def posList : List (Nat × Nat) := [(91801, 2), (91802, 2), (91803, 2), (91805, 1), (91806, 1), (91807, 1), (91813, 1), (91814, 1), (91815, 3), (91821, 1), (91822, 1), (91823, 1), (91829, 3), (91830, 1), (91831, 1), (91837, 1), (91838, 3), (91841, 2), (91843, 2), (91846, 3), (91847, 1), (91849, 2), (91851, 2), (91853, 1), (91855, 1), (91857, 2), (91861, 1), (91862, 1), (91869, 1), (91870, 1), (91871, 1), (91873, 2), (91874, 2), (91877, 1), (91878, 3), (91879, 1), (91882, 2), (91883, 2), (91885, 1), (91886, 1), (91887, 1), (91889, 2), (91893, 1), (91894, 1), (91895, 1), (91897, 2), (91901, 1), (91903, 1), (91905, 2), (91906, 2), (91907, 2), (91909, 1), (91910, 3), (91911, 1), (91915, 2), (91918, 1), (91919, 3), (91921, 2), (91923, 2), (91927, 3), (91930, 2), (91931, 2), (91933, 1), (91934, 1), (91937, 2), (91938, 2), (91941, 1), (91942, 1), (91943, 1), (91945, 2), (91947, 2), (91949, 1), (91951, 1), (91954, 2), (91957, 1), (91958, 1), (91959, 3), (91961, 2), (91965, 1), (91966, 1), (91967, 1), (91969, 2), (91970, 2), (91974, 1), (91977, 2), (91981, 1), (91982, 1), (91983, 1), (91985, 2), (91990, 1), (91991, 1), (91997, 1), (91999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero460F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos460F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck460F

#print axioms MonskyCheck460F.sel_zero460F
#print axioms MonskyCheck460F.sel_pos460F
