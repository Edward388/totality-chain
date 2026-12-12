/-
  bsd/MonskyCheck980F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 195801 ≤ n ≤ 196000, the lists of
  bsd/MonskyCheck980, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero980F   s₂(n) = 0 for every n in zeroList
    sel_pos980F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck980F
open MonskyCheck MonskyFast

def zeroList : List Nat := [195801, 195802, 195803, 195810, 195826, 195827, 195833, 195834, 195835, 195841, 195842, 195851, 195866, 195873, 195882, 195883, 195890, 195897, 195898, 195906, 195907, 195923, 195931, 195945, 195946, 195947, 195963, 195969, 195970, 195971, 195978, 195985, 195987]
def posList : List (Nat × Nat) := [(195805, 3), (195806, 3), (195807, 1), (195809, 2), (195811, 2), (195814, 3), (195815, 1), (195817, 2), (195818, 2), (195819, 2), (195821, 1), (195823, 1), (195829, 1), (195830, 1), (195837, 1), (195838, 1), (195839, 1), (195843, 4), (195845, 1), (195846, 1), (195847, 1), (195854, 1), (195855, 1), (195857, 2), (195859, 2), (195861, 1), (195862, 1), (195863, 1), (195865, 2), (195869, 1), (195870, 3), (195874, 2), (195877, 1), (195878, 1), (195879, 1), (195881, 2), (195886, 1), (195887, 1), (195889, 2), (195891, 2), (195893, 1), (195895, 1), (195901, 1), (195905, 2), (195909, 1), (195910, 1), (195911, 1), (195913, 2), (195914, 2), (195915, 2), (195917, 1), (195918, 1), (195919, 1), (195922, 2), (195926, 1), (195927, 1), (195929, 2), (195933, 3), (195934, 1), (195935, 1), (195937, 2), (195941, 3), (195943, 1), (195949, 1), (195954, 2), (195955, 2), (195958, 1), (195959, 3), (195961, 2), (195962, 2), (195965, 1), (195967, 1), (195973, 1), (195974, 1), (195977, 2), (195979, 2), (195981, 1), (195982, 1), (195983, 1), (195986, 2), (195989, 1), (195990, 1), (195991, 1), (195995, 2), (195997, 1), (195998, 1), (195999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero980F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos980F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck980F

#print axioms MonskyCheck980F.sel_zero980F
#print axioms MonskyCheck980F.sel_pos980F
