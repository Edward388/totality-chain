/-
  bsd/MonskyCheck195F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 38801 ≤ n ≤ 39000, the lists of
  bsd/MonskyCheck195, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero195F   s₂(n) = 0 for every n in zeroList
    sel_pos195F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck195F
open MonskyCheck MonskyFast

def zeroList : List Nat := [38802, 38803, 38811, 38818, 38842, 38843, 38851, 38858, 38859, 38867, 38874, 38881, 38891, 38899, 38913, 38923, 38929, 38930, 38931, 38937, 38938, 38939, 38946, 38947, 38954, 38963, 38969, 38971, 38994]
def posList : List (Nat × Nat) := [(38801, 2), (38805, 1), (38806, 1), (38807, 1), (38810, 2), (38813, 1), (38814, 1), (38815, 1), (38819, 2), (38821, 1), (38822, 1), (38823, 1), (38827, 2), (38830, 1), (38831, 3), (38833, 2), (38834, 2), (38837, 1), (38838, 1), (38839, 1), (38845, 1), (38846, 1), (38847, 1), (38849, 2), (38854, 1), (38855, 1), (38861, 1), (38863, 1), (38865, 2), (38866, 2), (38869, 1), (38873, 2), (38877, 1), (38878, 1), (38879, 3), (38882, 2), (38883, 2), (38885, 1), (38886, 3), (38887, 1), (38890, 2), (38893, 1), (38894, 1), (38895, 1), (38897, 2), (38901, 1), (38902, 1), (38903, 1), (38905, 2), (38909, 1), (38910, 1), (38911, 3), (38914, 2), (38915, 2), (38917, 1), (38918, 1), (38919, 1), (38921, 2), (38922, 2), (38926, 1), (38927, 1), (38933, 1), (38935, 3), (38941, 1), (38942, 1), (38945, 2), (38949, 1), (38951, 1), (38953, 2), (38957, 1), (38958, 1), (38959, 1), (38965, 1), (38966, 1), (38967, 1), (38973, 1), (38974, 1), (38977, 2), (38978, 2), (38981, 3), (38982, 3), (38983, 3), (38985, 2), (38986, 2), (38987, 2), (38989, 1), (38990, 1), (38991, 1), (38993, 2), (38995, 2), (38998, 1), (38999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero195F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos195F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck195F

#print axioms MonskyCheck195F.sel_zero195F
#print axioms MonskyCheck195F.sel_pos195F
