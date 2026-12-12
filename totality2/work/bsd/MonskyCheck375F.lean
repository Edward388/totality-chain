/-
  bsd/MonskyCheck375F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 74801 ≤ n ≤ 75000, the lists of
  bsd/MonskyCheck375, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero375F   s₂(n) = 0 for every n in zeroList
    sel_pos375F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck375F
open MonskyCheck MonskyFast

def zeroList : List Nat := [74801, 74811, 74819, 74827, 74833, 74842, 74843, 74858, 74859, 74865, 74866, 74891, 74913, 74915, 74922, 74923, 74931, 74937, 74938, 74946, 74947, 74962, 74963, 74986, 74987, 74993, 74995]
def posList : List (Nat × Nat) := [(74802, 2), (74803, 2), (74805, 1), (74806, 3), (74807, 1), (74809, 2), (74810, 2), (74813, 1), (74814, 3), (74815, 1), (74818, 2), (74821, 1), (74822, 3), (74829, 1), (74830, 1), (74831, 1), (74834, 2), (74837, 1), (74838, 1), (74839, 1), (74841, 2), (74845, 3), (74846, 1), (74847, 1), (74854, 1), (74855, 1), (74857, 2), (74861, 1), (74863, 1), (74869, 1), (74870, 1), (74873, 2), (74874, 2), (74877, 1), (74878, 1), (74879, 1), (74881, 2), (74882, 2), (74883, 2), (74885, 1), (74886, 1), (74887, 1), (74890, 2), (74893, 1), (74894, 1), (74895, 1), (74897, 2), (74901, 1), (74902, 1), (74903, 1), (74905, 2), (74906, 2), (74909, 1), (74910, 1), (74911, 1), (74914, 2), (74917, 1), (74918, 1), (74919, 1), (74926, 1), (74927, 1), (74929, 2), (74930, 2), (74933, 1), (74935, 1), (74939, 2), (74941, 1), (74942, 1), (74945, 2), (74949, 1), (74951, 1), (74953, 2), (74954, 2), (74955, 2), (74957, 1), (74959, 1), (74965, 1), (74966, 1), (74967, 1), (74969, 2), (74971, 2), (74973, 1), (74974, 1), (74977, 2), (74978, 2), (74981, 3), (74982, 1), (74983, 3), (74985, 2), (74989, 3), (74990, 1), (74991, 1), (74994, 2), (74998, 1), (74999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero375F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos375F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck375F

#print axioms MonskyCheck375F.sel_zero375F
#print axioms MonskyCheck375F.sel_pos375F
