/-
  bsd/MonskyCheck405F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 80801 ≤ n ≤ 81000, the lists of
  bsd/MonskyCheck405, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero405F   s₂(n) = 0 for every n in zeroList
    sel_pos405F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck405F
open MonskyCheck MonskyFast

def zeroList : List Nat := [80803, 80819, 80826, 80827, 80834, 80841, 80843, 80851, 80858, 80867, 80882, 80889, 80891, 80898, 80907, 80913, 80915, 80921, 80923, 80930, 80931, 80961, 80963, 80969, 80978, 80979, 80986, 80993, 80994, 80995]
def posList : List (Nat × Nat) := [(80805, 1), (80806, 1), (80807, 1), (80809, 2), (80810, 2), (80813, 1), (80814, 1), (80815, 1), (80817, 2), (80818, 2), (80821, 3), (80822, 1), (80823, 1), (80830, 1), (80831, 1), (80833, 2), (80835, 2), (80837, 1), (80839, 1), (80842, 2), (80845, 1), (80846, 1), (80849, 2), (80853, 1), (80854, 1), (80855, 1), (80857, 2), (80859, 2), (80861, 1), (80862, 1), (80863, 1), (80866, 2), (80869, 1), (80870, 1), (80871, 1), (80873, 2), (80877, 1), (80878, 1), (80879, 3), (80881, 2), (80885, 1), (80886, 1), (80887, 1), (80890, 2), (80893, 3), (80894, 1), (80895, 1), (80897, 2), (80902, 3), (80903, 3), (80905, 2), (80906, 2), (80909, 1), (80911, 1), (80914, 2), (80917, 1), (80918, 1), (80922, 2), (80926, 1), (80927, 1), (80929, 2), (80933, 1), (80934, 1), (80935, 1), (80938, 2), (80939, 2), (80941, 3), (80942, 1), (80943, 1), (80945, 2), (80947, 2), (80953, 2), (80954, 2), (80957, 1), (80958, 1), (80959, 1), (80962, 2), (80965, 1), (80966, 1), (80967, 1), (80970, 2), (80971, 2), (80974, 1), (80977, 2), (80981, 1), (80983, 3), (80985, 2), (80987, 2), (80989, 1), (80990, 1), (80998, 1), (80999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero405F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos405F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck405F

#print axioms MonskyCheck405F.sel_zero405F
#print axioms MonskyCheck405F.sel_pos405F
