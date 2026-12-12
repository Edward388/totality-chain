/-
  bsd/MonskyCheck200F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 39801 ≤ n ≤ 40000, the lists of
  bsd/MonskyCheck200, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero200F   s₂(n) = 0 for every n in zeroList
    sel_pos200F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck200F
open MonskyCheck MonskyFast

def zeroList : List Nat := [39801, 39811, 39827, 39842, 39858, 39865, 39866, 39867, 39873, 39881, 39883, 39890, 39898, 39905, 39907, 39923, 39938, 39939, 39945, 39946, 39947, 39954, 39962, 39970, 39971, 39979, 39985, 39993, 39994]
def posList : List (Nat × Nat) := [(39802, 2), (39803, 2), (39805, 1), (39806, 1), (39810, 2), (39813, 3), (39814, 3), (39815, 1), (39817, 2), (39818, 2), (39819, 2), (39821, 1), (39822, 1), (39823, 1), (39826, 2), (39829, 1), (39830, 3), (39831, 1), (39833, 2), (39835, 2), (39838, 1), (39839, 1), (39841, 2), (39845, 1), (39846, 1), (39847, 1), (39849, 2), (39851, 2), (39853, 1), (39854, 1), (39855, 1), (39857, 2), (39859, 2), (39862, 3), (39863, 1), (39869, 1), (39871, 1), (39874, 2), (39877, 1), (39878, 1), (39885, 1), (39887, 1), (39889, 4), (39891, 2), (39893, 1), (39894, 1), (39895, 3), (39899, 2), (39901, 1), (39902, 1), (39903, 1), (39909, 1), (39910, 1), (39911, 1), (39913, 2), (39914, 2), (39917, 1), (39918, 1), (39919, 1), (39921, 2), (39922, 2), (39926, 1), (39927, 1), (39929, 2), (39931, 2), (39934, 3), (39937, 2), (39941, 1), (39943, 1), (39949, 1), (39953, 2), (39955, 2), (39957, 1), (39958, 1), (39959, 3), (39961, 4), (39963, 2), (39965, 1), (39966, 1), (39967, 1), (39973, 1), (39974, 1), (39977, 2), (39981, 1), (39982, 1), (39983, 1), (39986, 2), (39989, 1), (39990, 1), (39991, 3), (39995, 2), (39997, 1), (39998, 3), (39999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero200F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos200F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck200F

#print axioms MonskyCheck200F.sel_zero200F
#print axioms MonskyCheck200F.sel_pos200F
