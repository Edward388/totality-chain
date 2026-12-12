/-
  bsd/MonskyCheck310F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 61801 ≤ n ≤ 62000, the lists of
  bsd/MonskyCheck310, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero310F   s₂(n) = 0 for every n in zeroList
    sel_pos310F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck310F
open MonskyCheck MonskyFast

def zeroList : List Nat := [61802, 61810, 61818, 61819, 61826, 61827, 61833, 61834, 61835, 61841, 61842, 61843, 61851, 61858, 61859, 61881, 61882, 61883, 61890, 61897, 61898, 61905, 61906, 61907, 61914, 61915, 61921, 61930, 61931, 61963, 61970, 61979, 61986, 61987, 61995]
def posList : List (Nat × Nat) := [(61801, 2), (61805, 1), (61806, 1), (61807, 1), (61809, 2), (61811, 2), (61813, 1), (61814, 1), (61815, 3), (61817, 2), (61822, 1), (61823, 1), (61829, 3), (61837, 1), (61845, 1), (61847, 1), (61849, 2), (61853, 1), (61855, 3), (61861, 1), (61862, 1), (61863, 1), (61865, 2), (61867, 2), (61869, 1), (61870, 1), (61871, 1), (61873, 2), (61874, 2), (61877, 1), (61878, 1), (61879, 1), (61885, 1), (61886, 1), (61889, 2), (61891, 2), (61894, 1), (61895, 1), (61899, 2), (61901, 1), (61903, 1), (61909, 1), (61910, 1), (61913, 2), (61917, 1), (61918, 1), (61919, 3), (61922, 2), (61923, 2), (61926, 3), (61927, 1), (61933, 1), (61934, 1), (61935, 3), (61937, 4), (61939, 2), (61941, 1), (61942, 1), (61943, 3), (61945, 2), (61946, 2), (61949, 1), (61951, 1), (61953, 2), (61954, 2), (61955, 2), (61957, 1), (61958, 1), (61959, 1), (61961, 2), (61962, 2), (61966, 1), (61967, 1), (61969, 2), (61971, 2), (61973, 3), (61977, 2), (61978, 2), (61981, 1), (61982, 3), (61989, 1), (61990, 1), (61991, 1), (61993, 2), (61994, 2), (61997, 1), (61998, 1), (61999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero310F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos310F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck310F

#print axioms MonskyCheck310F.sel_zero310F
#print axioms MonskyCheck310F.sel_pos310F
