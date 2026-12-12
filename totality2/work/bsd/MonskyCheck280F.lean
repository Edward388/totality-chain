/-
  bsd/MonskyCheck280F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 55801 ≤ n ≤ 56000, the lists of
  bsd/MonskyCheck280, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero280F   s₂(n) = 0 for every n in zeroList
    sel_pos280F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck280F
open MonskyCheck MonskyFast

def zeroList : List Nat := [55802, 55803, 55810, 55819, 55833, 55834, 55841, 55843, 55851, 55857, 55858, 55873, 55882, 55883, 55891, 55905, 55907, 55914, 55929, 55930, 55931, 55937, 55938, 55945, 55947, 55954, 55961, 55978, 55979, 55987, 55994, 55995]
def posList : List (Nat × Nat) := [(55801, 4), (55805, 3), (55806, 1), (55807, 1), (55813, 1), (55814, 1), (55817, 2), (55821, 1), (55822, 1), (55823, 1), (55826, 2), (55829, 1), (55830, 1), (55831, 1), (55835, 2), (55837, 1), (55838, 1), (55839, 1), (55842, 2), (55846, 1), (55847, 1), (55849, 2), (55853, 1), (55855, 1), (55859, 2), (55861, 1), (55862, 1), (55865, 2), (55866, 2), (55867, 2), (55869, 1), (55870, 1), (55871, 1), (55874, 2), (55877, 1), (55878, 1), (55879, 1), (55885, 1), (55886, 1), (55887, 1), (55889, 2), (55893, 1), (55894, 1), (55895, 1), (55897, 2), (55898, 2), (55901, 1), (55903, 1), (55906, 2), (55910, 1), (55911, 1), (55913, 2), (55915, 2), (55918, 3), (55919, 1), (55921, 2), (55922, 2), (55923, 2), (55927, 1), (55933, 1), (55934, 1), (55941, 1), (55942, 1), (55943, 1), (55946, 2), (55949, 1), (55951, 1), (55957, 1), (55959, 1), (55963, 2), (55965, 1), (55966, 1), (55967, 1), (55969, 2), (55970, 2), (55973, 1), (55974, 3), (55977, 2), (55981, 1), (55982, 1), (55983, 1), (55985, 2), (55986, 2), (55990, 1), (55991, 1), (55993, 2), (55997, 1), (55999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero280F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos280F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck280F

#print axioms MonskyCheck280F.sel_zero280F
#print axioms MonskyCheck280F.sel_pos280F
