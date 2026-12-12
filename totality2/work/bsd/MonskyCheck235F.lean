/-
  bsd/MonskyCheck235F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 46801 ≤ n ≤ 47000, the lists of
  bsd/MonskyCheck235, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero235F   s₂(n) = 0 for every n in zeroList
    sel_pos235F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck235F
open MonskyCheck MonskyFast

def zeroList : List Nat := [46811, 46819, 46826, 46835, 46842, 46843, 46849, 46851, 46857, 46859, 46865, 46866, 46867, 46873, 46874, 46882, 46883, 46891, 46898, 46905, 46906, 46913, 46914, 46915, 46922, 46923, 46929, 46931, 46937, 46939, 46963, 46978, 46986, 46987, 46995]
def posList : List (Nat × Nat) := [(46801, 4), (46802, 2), (46803, 2), (46805, 1), (46806, 1), (46807, 1), (46810, 2), (46814, 3), (46815, 3), (46817, 2), (46821, 1), (46822, 1), (46823, 3), (46829, 1), (46830, 1), (46831, 1), (46833, 2), (46834, 2), (46837, 1), (46838, 1), (46839, 1), (46841, 2), (46846, 1), (46847, 3), (46853, 1), (46855, 1), (46858, 2), (46861, 1), (46862, 1), (46869, 1), (46870, 1), (46871, 1), (46877, 1), (46878, 3), (46879, 1), (46885, 1), (46886, 1), (46887, 1), (46889, 2), (46894, 1), (46895, 1), (46897, 2), (46901, 1), (46902, 1), (46903, 1), (46907, 2), (46909, 1), (46910, 1), (46911, 1), (46918, 1), (46919, 1), (46921, 2), (46927, 3), (46933, 1), (46934, 1), (46938, 2), (46941, 1), (46943, 1), (46945, 2), (46946, 2), (46947, 2), (46949, 1), (46951, 1), (46954, 2), (46955, 2), (46957, 1), (46958, 1), (46959, 1), (46961, 2), (46965, 1), (46966, 1), (46967, 1), (46969, 2), (46970, 2), (46973, 1), (46974, 1), (46977, 2), (46979, 2), (46981, 1), (46983, 1), (46985, 2), (46990, 1), (46993, 2), (46994, 2), (46997, 1), (46999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero235F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos235F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck235F

#print axioms MonskyCheck235F.sel_zero235F
#print axioms MonskyCheck235F.sel_pos235F
