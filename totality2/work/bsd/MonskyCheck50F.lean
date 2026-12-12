/-
  bsd/MonskyCheck50F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 9801 ≤ n ≤ 10000, the lists of
  bsd/MonskyCheck50, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero50F   s₂(n) = 0 for every n in zeroList
    sel_pos50F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck50F
open MonskyCheck MonskyFast

def zeroList : List Nat := [9803, 9811, 9818, 9834, 9842, 9843, 9851, 9859, 9866, 9883, 9889, 9897, 9899, 9905, 9906, 9907, 9914, 9921, 9923, 9930, 9931, 9937, 9946, 9969, 9970, 9977, 9978, 9987, 9993, 9994]
def posList : List (Nat × Nat) := [(9805, 1), (9806, 1), (9807, 1), (9809, 4), (9813, 1), (9814, 1), (9815, 1), (9817, 2), (9821, 1), (9822, 1), (9823, 1), (9827, 2), (9829, 1), (9830, 1), (9831, 1), (9833, 2), (9835, 2), (9838, 1), (9839, 1), (9841, 2), (9845, 1), (9847, 1), (9853, 1), (9854, 1), (9857, 2), (9858, 2), (9861, 1), (9862, 1), (9863, 3), (9865, 2), (9867, 2), (9869, 1), (9870, 1), (9871, 1), (9874, 2), (9877, 1), (9878, 3), (9879, 1), (9881, 4), (9885, 1), (9886, 1), (9887, 1), (9890, 2), (9893, 1), (9894, 1), (9895, 1), (9901, 1), (9902, 1), (9903, 1), (9910, 1), (9911, 1), (9913, 2), (9915, 2), (9917, 1), (9919, 1), (9926, 1), (9929, 2), (9933, 1), (9934, 1), (9935, 1), (9938, 2), (9939, 2), (9941, 1), (9942, 3), (9943, 1), (9949, 1), (9951, 1), (9953, 2), (9955, 2), (9957, 1), (9958, 1), (9959, 1), (9961, 2), (9962, 2), (9965, 1), (9966, 1), (9967, 1), (9973, 1), (9974, 1), (9979, 2), (9982, 1), (9983, 1), (9985, 2), (9986, 2), (9989, 1), (9991, 3), (9995, 2), (9997, 1), (9998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero50F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos50F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck50F

#print axioms MonskyCheck50F.sel_zero50F
#print axioms MonskyCheck50F.sel_pos50F
