/-
  bsd/MonskyCheck490F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 97801 ≤ n ≤ 98000, the lists of
  bsd/MonskyCheck490, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero490F   s₂(n) = 0 for every n in zeroList
    sel_pos490F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck490F
open MonskyCheck MonskyFast

def zeroList : List Nat := [97801, 97802, 97809, 97810, 97811, 97818, 97819, 97827, 97833, 97834, 97835, 97842, 97843, 97859, 97867, 97882, 97883, 97890, 97891, 97898, 97899, 97913, 97915, 97922, 97931, 97939, 97946, 97955, 97962, 97963, 97970, 97978, 97986, 97987]
def posList : List (Nat × Nat) := [(97805, 3), (97806, 1), (97807, 1), (97813, 1), (97814, 1), (97815, 1), (97817, 2), (97822, 1), (97823, 1), (97826, 4), (97829, 1), (97837, 1), (97838, 1), (97841, 2), (97845, 1), (97846, 1), (97847, 1), (97849, 2), (97854, 1), (97855, 1), (97858, 2), (97861, 1), (97862, 1), (97863, 1), (97869, 1), (97870, 1), (97871, 1), (97873, 2), (97874, 2), (97877, 1), (97878, 1), (97879, 1), (97881, 2), (97885, 1), (97886, 1), (97887, 1), (97894, 1), (97895, 1), (97897, 2), (97901, 1), (97903, 3), (97905, 2), (97906, 2), (97907, 2), (97909, 1), (97910, 1), (97914, 2), (97917, 1), (97918, 1), (97919, 1), (97921, 2), (97923, 2), (97926, 1), (97927, 1), (97930, 2), (97933, 1), (97934, 3), (97935, 3), (97937, 2), (97941, 1), (97942, 1), (97943, 1), (97945, 2), (97949, 1), (97953, 2), (97954, 2), (97957, 1), (97958, 1), (97959, 1), (97961, 2), (97966, 1), (97967, 1), (97973, 1), (97977, 2), (97979, 2), (97981, 3), (97982, 1), (97985, 2), (97989, 1), (97990, 1), (97991, 1), (97993, 2), (97994, 2), (97995, 2), (97998, 1), (97999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero490F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos490F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck490F

#print axioms MonskyCheck490F.sel_zero490F
#print axioms MonskyCheck490F.sel_pos490F
