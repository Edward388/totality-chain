/-
  bsd/MonskyCheck325F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 64801 ≤ n ≤ 65000, the lists of
  bsd/MonskyCheck325, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero325F   s₂(n) = 0 for every n in zeroList
    sel_pos325F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck325F
open MonskyCheck MonskyFast

def zeroList : List Nat := [64801, 64811, 64826, 64833, 64835, 64841, 64843, 64851, 64858, 64874, 64883, 64891, 64898, 64905, 64906, 64913, 64914, 64915, 64922, 64923, 64929, 64938, 64954, 64963, 64978, 64986, 64987]
def posList : List (Nat × Nat) := [(64802, 2), (64803, 2), (64805, 1), (64806, 1), (64807, 1), (64810, 2), (64813, 3), (64814, 3), (64815, 1), (64817, 2), (64819, 2), (64821, 1), (64822, 1), (64823, 1), (64829, 1), (64830, 3), (64831, 1), (64834, 2), (64837, 1), (64838, 1), (64839, 1), (64842, 2), (64846, 1), (64847, 1), (64849, 2), (64853, 1), (64855, 1), (64857, 2), (64859, 2), (64861, 1), (64862, 3), (64865, 2), (64866, 2), (64867, 2), (64869, 1), (64870, 1), (64871, 1), (64873, 2), (64877, 1), (64878, 1), (64879, 1), (64882, 2), (64885, 1), (64886, 1), (64887, 1), (64889, 2), (64893, 1), (64894, 1), (64895, 1), (64897, 2), (64901, 1), (64902, 1), (64903, 3), (64907, 2), (64909, 3), (64910, 1), (64911, 1), (64918, 1), (64919, 1), (64921, 2), (64927, 1), (64930, 2), (64931, 2), (64933, 1), (64934, 1), (64937, 2), (64939, 2), (64941, 1), (64942, 1), (64943, 1), (64945, 2), (64946, 2), (64947, 2), (64949, 1), (64951, 1), (64955, 2), (64957, 3), (64958, 1), (64959, 1), (64961, 2), (64965, 1), (64966, 3), (64967, 1), (64969, 2), (64970, 2), (64973, 1), (64979, 2), (64981, 1), (64982, 1), (64983, 1), (64985, 2), (64990, 1), (64991, 3), (64993, 2), (64994, 2), (64995, 2), (64997, 1), (64999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero325F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos325F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck325F

#print axioms MonskyCheck325F.sel_zero325F
#print axioms MonskyCheck325F.sel_pos325F
