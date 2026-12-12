/-
  bsd/MonskyCheck350F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 69801 ≤ n ≤ 70000, the lists of
  bsd/MonskyCheck350, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero350F   s₂(n) = 0 for every n in zeroList
    sel_pos350F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck350F
open MonskyCheck MonskyFast

def zeroList : List Nat := [69810, 69811, 69818, 69827, 69834, 69835, 69841, 69859, 69873, 69882, 69883, 69891, 69898, 69899, 69906, 69914, 69931, 69945, 69947, 69954, 69955, 69961, 69962, 69963, 69970, 69977, 69978, 69979, 69987, 69994]
def posList : List (Nat × Nat) := [(69801, 2), (69802, 2), (69805, 1), (69806, 1), (69807, 1), (69809, 2), (69814, 1), (69815, 1), (69821, 1), (69823, 1), (69826, 2), (69829, 1), (69830, 1), (69833, 2), (69837, 1), (69838, 1), (69839, 1), (69842, 2), (69843, 2), (69845, 3), (69846, 1), (69847, 1), (69851, 2), (69853, 1), (69854, 1), (69855, 1), (69857, 2), (69861, 1), (69862, 1), (69863, 1), (69865, 4), (69866, 2), (69869, 1), (69870, 3), (69871, 1), (69877, 1), (69878, 1), (69879, 1), (69881, 2), (69886, 1), (69887, 1), (69889, 2), (69890, 2), (69893, 1), (69895, 1), (69897, 2), (69901, 1), (69902, 3), (69905, 2), (69907, 2), (69909, 1), (69910, 1), (69911, 1), (69913, 2), (69915, 2), (69917, 1), (69918, 1), (69919, 1), (69922, 2), (69926, 1), (69927, 1), (69929, 2), (69933, 1), (69934, 3), (69935, 1), (69937, 2), (69941, 1), (69942, 1), (69943, 1), (69946, 2), (69949, 1), (69951, 1), (69953, 2), (69958, 1), (69959, 1), (69965, 1), (69967, 1), (69969, 2), (69971, 2), (69973, 1), (69974, 3), (69981, 1), (69982, 1), (69983, 3), (69985, 2), (69986, 2), (69989, 1), (69990, 1), (69991, 1), (69995, 2), (69997, 1), (69998, 1), (69999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero350F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos350F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck350F

#print axioms MonskyCheck350F.sel_zero350F
#print axioms MonskyCheck350F.sel_pos350F
