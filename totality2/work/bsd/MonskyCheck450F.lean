/-
  bsd/MonskyCheck450F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 89801 ≤ n ≤ 90000, the lists of
  bsd/MonskyCheck450, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero450F   s₂(n) = 0 for every n in zeroList
    sel_pos450F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck450F
open MonskyCheck MonskyFast

def zeroList : List Nat := [89803, 89810, 89818, 89819, 89834, 89841, 89842, 89843, 89857, 89858, 89859, 89867, 89881, 89890, 89891, 89898, 89899, 89907, 89913, 89914, 89923, 89939, 89961, 89963, 89969, 89979, 89986, 89994]
def posList : List (Nat × Nat) := [(89801, 2), (89805, 1), (89806, 1), (89807, 3), (89809, 2), (89813, 1), (89814, 1), (89815, 1), (89821, 1), (89822, 3), (89823, 1), (89826, 2), (89827, 2), (89830, 1), (89831, 1), (89833, 2), (89835, 2), (89837, 1), (89839, 1), (89845, 1), (89846, 1), (89849, 2), (89851, 2), (89853, 1), (89854, 1), (89855, 1), (89861, 1), (89862, 1), (89863, 1), (89869, 1), (89870, 1), (89871, 1), (89873, 2), (89877, 1), (89878, 1), (89882, 2), (89885, 1), (89886, 1), (89887, 1), (89893, 1), (89894, 1), (89895, 3), (89897, 2), (89902, 3), (89905, 2), (89906, 2), (89909, 1), (89911, 1), (89917, 1), (89918, 1), (89921, 2), (89922, 2), (89926, 1), (89927, 1), (89929, 2), (89931, 2), (89933, 1), (89934, 3), (89935, 1), (89938, 2), (89941, 3), (89942, 1), (89943, 1), (89945, 2), (89947, 2), (89949, 1), (89951, 1), (89953, 2), (89954, 4), (89957, 1), (89958, 1), (89959, 1), (89962, 2), (89965, 1), (89966, 1), (89967, 1), (89970, 2), (89971, 2), (89974, 1), (89977, 2), (89978, 2), (89981, 1), (89983, 1), (89985, 2), (89989, 1), (89990, 1), (89993, 2), (89995, 2), (89997, 1), (89998, 1), (89999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero450F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos450F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck450F

#print axioms MonskyCheck450F.sel_zero450F
#print axioms MonskyCheck450F.sel_pos450F
