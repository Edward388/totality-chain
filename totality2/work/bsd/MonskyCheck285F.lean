/-
  bsd/MonskyCheck285F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 56801 ≤ n ≤ 57000, the lists of
  bsd/MonskyCheck285, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero285F   s₂(n) = 0 for every n in zeroList
    sel_pos285F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck285F
open MonskyCheck MonskyFast

def zeroList : List Nat := [56802, 56810, 56811, 56827, 56834, 56841, 56843, 56858, 56881, 56883, 56891, 56906, 56913, 56914, 56915, 56922, 56923, 56930, 56931, 56937, 56939, 56945, 56946, 56954, 56955, 56962, 56963, 56969, 56977, 56985, 56986]
def posList : List (Nat × Nat) := [(56801, 2), (56803, 2), (56805, 1), (56806, 1), (56807, 1), (56809, 2), (56813, 1), (56814, 1), (56815, 1), (56818, 2), (56819, 2), (56821, 1), (56822, 1), (56823, 1), (56829, 1), (56830, 1), (56831, 1), (56833, 2), (56837, 1), (56838, 1), (56839, 3), (56842, 2), (56845, 3), (56846, 1), (56847, 1), (56849, 2), (56851, 2), (56854, 1), (56855, 1), (56857, 2), (56859, 2), (56861, 1), (56863, 1), (56865, 2), (56866, 2), (56867, 2), (56869, 3), (56873, 2), (56874, 2), (56877, 1), (56878, 1), (56879, 3), (56882, 2), (56885, 1), (56886, 1), (56887, 1), (56890, 2), (56893, 1), (56894, 1), (56895, 1), (56897, 2), (56899, 2), (56901, 1), (56902, 1), (56903, 1), (56905, 2), (56909, 1), (56910, 1), (56911, 1), (56917, 1), (56918, 1), (56919, 1), (56921, 2), (56926, 1), (56927, 1), (56929, 2), (56935, 1), (56941, 1), (56942, 1), (56947, 2), (56949, 1), (56951, 1), (56957, 1), (56958, 1), (56959, 3), (56965, 1), (56966, 1), (56967, 1), (56971, 2), (56973, 3), (56974, 1), (56978, 2), (56981, 1), (56982, 1), (56983, 1), (56989, 1), (56990, 3), (56993, 2), (56994, 2), (56995, 2), (56998, 1), (56999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero285F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos285F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck285F

#print axioms MonskyCheck285F.sel_zero285F
#print axioms MonskyCheck285F.sel_pos285F
