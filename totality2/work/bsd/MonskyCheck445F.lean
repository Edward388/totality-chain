/-
  bsd/MonskyCheck445F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 88801 ≤ n ≤ 89000, the lists of
  bsd/MonskyCheck445, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero445F   s₂(n) = 0 for every n in zeroList
    sel_pos445F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck445F
open MonskyCheck MonskyFast

def zeroList : List Nat := [88810, 88811, 88818, 88819, 88826, 88833, 88835, 88843, 88865, 88867, 88874, 88882, 88883, 88890, 88891, 88899, 88905, 88906, 88907, 88914, 88915, 88930, 88946, 88953, 88962, 88971, 88987]
def posList : List (Nat × Nat) := [(88801, 2), (88802, 2), (88805, 3), (88807, 1), (88809, 2), (88813, 1), (88815, 1), (88817, 2), (88822, 1), (88823, 1), (88827, 2), (88829, 1), (88831, 1), (88834, 2), (88838, 3), (88841, 4), (88842, 2), (88845, 1), (88846, 3), (88847, 1), (88849, 2), (88851, 2), (88853, 1), (88854, 1), (88855, 1), (88858, 2), (88859, 2), (88861, 1), (88862, 1), (88863, 1), (88869, 1), (88870, 1), (88871, 1), (88873, 2), (88877, 1), (88878, 1), (88879, 1), (88881, 2), (88885, 3), (88887, 1), (88889, 2), (88895, 1), (88897, 2), (88898, 2), (88901, 1), (88903, 1), (88909, 1), (88910, 1), (88913, 2), (88917, 1), (88918, 1), (88919, 1), (88921, 2), (88922, 2), (88923, 2), (88926, 1), (88927, 1), (88931, 2), (88933, 3), (88934, 1), (88937, 2), (88939, 2), (88941, 1), (88942, 3), (88943, 1), (88945, 2), (88949, 1), (88951, 1), (88954, 2), (88955, 2), (88957, 1), (88958, 1), (88959, 1), (88961, 2), (88963, 2), (88966, 1), (88967, 1), (88969, 2), (88970, 2), (88973, 3), (88977, 2), (88978, 4), (88979, 2), (88981, 1), (88982, 1), (88986, 2), (88989, 1), (88990, 1), (88991, 3), (88993, 2), (88994, 2), (88995, 2), (88997, 1), (88998, 1), (88999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero445F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos445F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck445F

#print axioms MonskyCheck445F.sel_zero445F
#print axioms MonskyCheck445F.sel_pos445F
