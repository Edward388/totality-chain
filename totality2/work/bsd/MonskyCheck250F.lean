/-
  bsd/MonskyCheck250F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 49801 ≤ n ≤ 50000, the lists of
  bsd/MonskyCheck250, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero250F   s₂(n) = 0 for every n in zeroList
    sel_pos250F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck250F
open MonskyCheck MonskyFast

def zeroList : List Nat := [49809, 49810, 49811, 49819, 49827, 49834, 49835, 49843, 49857, 49859, 49866, 49874, 49881, 49883, 49891, 49898, 49907, 49922, 49930, 49938, 49939, 49945, 49947, 49953, 49955, 49962, 49969, 49978, 49979]
def posList : List (Nat × Nat) := [(49801, 2), (49802, 2), (49803, 2), (49805, 1), (49807, 1), (49813, 3), (49814, 1), (49817, 2), (49821, 1), (49822, 1), (49823, 1), (49826, 2), (49829, 1), (49830, 1), (49831, 1), (49837, 1), (49838, 1), (49839, 1), (49841, 2), (49845, 1), (49846, 1), (49847, 3), (49849, 2), (49853, 1), (49854, 1), (49858, 2), (49861, 1), (49862, 3), (49863, 1), (49865, 2), (49867, 2), (49870, 1), (49871, 1), (49873, 2), (49877, 1), (49879, 3), (49885, 1), (49886, 1), (49889, 2), (49890, 2), (49893, 1), (49894, 1), (49895, 1), (49897, 2), (49899, 2), (49901, 1), (49902, 1), (49903, 1), (49906, 2), (49909, 1), (49910, 1), (49911, 1), (49913, 2), (49915, 2), (49917, 3), (49918, 1), (49919, 1), (49921, 2), (49926, 1), (49927, 1), (49929, 2), (49933, 1), (49934, 1), (49935, 1), (49937, 2), (49942, 1), (49943, 1), (49946, 2), (49949, 1), (49951, 1), (49954, 2), (49957, 1), (49958, 1), (49961, 2), (49963, 2), (49965, 1), (49966, 1), (49967, 1), (49970, 2), (49971, 2), (49974, 3), (49981, 1), (49982, 1), (49983, 1), (49985, 2), (49987, 2), (49989, 1), (49990, 1), (49991, 1), (49993, 2), (49994, 2), (49998, 1), (49999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero250F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos250F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck250F

#print axioms MonskyCheck250F.sel_zero250F
#print axioms MonskyCheck250F.sel_pos250F
