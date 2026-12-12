/-
  bsd/MonskyCheck240F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 47801 ≤ n ≤ 48000, the lists of
  bsd/MonskyCheck240, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero240F   s₂(n) = 0 for every n in zeroList
    sel_pos240F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck240F
open MonskyCheck MonskyFast

def zeroList : List Nat := [47802, 47810, 47818, 47819, 47834, 47841, 47842, 47843, 47849, 47866, 47867, 47874, 47883, 47890, 47891, 47897, 47899, 47913, 47914, 47923, 47930, 47931, 47938, 47939, 47945, 47946, 47947, 47955, 47962, 47963, 47985, 47993]
def posList : List (Nat × Nat) := [(47801, 2), (47803, 2), (47805, 1), (47806, 1), (47807, 1), (47809, 2), (47811, 2), (47813, 1), (47814, 1), (47815, 1), (47821, 1), (47822, 1), (47823, 1), (47829, 1), (47830, 1), (47831, 3), (47833, 2), (47837, 1), (47838, 1), (47839, 1), (47845, 1), (47846, 1), (47847, 1), (47851, 2), (47854, 1), (47855, 1), (47857, 2), (47858, 2), (47859, 2), (47861, 1), (47863, 1), (47865, 2), (47869, 1), (47870, 1), (47877, 1), (47878, 1), (47879, 1), (47881, 2), (47882, 2), (47885, 1), (47886, 1), (47887, 3), (47893, 1), (47894, 1), (47895, 1), (47901, 1), (47902, 1), (47903, 1), (47905, 2), (47906, 4), (47909, 1), (47910, 1), (47911, 1), (47917, 1), (47918, 1), (47919, 1), (47921, 2), (47926, 1), (47927, 1), (47929, 2), (47933, 1), (47935, 1), (47941, 1), (47942, 1), (47949, 1), (47951, 1), (47953, 2), (47954, 2), (47957, 3), (47958, 3), (47959, 1), (47965, 1), (47966, 1), (47967, 1), (47969, 2), (47973, 1), (47977, 2), (47978, 2), (47981, 1), (47982, 1), (47983, 1), (47986, 2), (47987, 2), (47989, 1), (47990, 1), (47991, 1), (47994, 2), (47995, 2), (47998, 1), (47999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero240F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos240F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck240F

#print axioms MonskyCheck240F.sel_zero240F
#print axioms MonskyCheck240F.sel_pos240F
