/-
  bsd/MonskyCheck395F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 78801 ≤ n ≤ 79000, the lists of
  bsd/MonskyCheck395, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero395F   s₂(n) = 0 for every n in zeroList
    sel_pos395F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck395F
open MonskyCheck MonskyFast

def zeroList : List Nat := [78801, 78803, 78811, 78827, 78834, 78835, 78843, 78874, 78882, 78883, 78891, 78905, 78915, 78922, 78938, 78945, 78954, 78962, 78963, 78970, 78971, 78978, 78979, 78986, 78987]
def posList : List (Nat × Nat) := [(78805, 3), (78806, 1), (78807, 1), (78809, 2), (78810, 2), (78814, 1), (78815, 1), (78817, 2), (78818, 2), (78819, 2), (78823, 1), (78826, 2), (78829, 3), (78830, 1), (78833, 2), (78837, 1), (78838, 1), (78839, 1), (78842, 2), (78845, 1), (78846, 1), (78847, 1), (78851, 2), (78853, 1), (78854, 3), (78855, 1), (78857, 2), (78859, 2), (78861, 1), (78862, 1), (78863, 3), (78865, 2), (78866, 2), (78869, 1), (78870, 3), (78871, 1), (78873, 2), (78877, 1), (78878, 1), (78879, 1), (78881, 2), (78886, 1), (78887, 1), (78889, 2), (78893, 1), (78895, 1), (78898, 2), (78899, 2), (78901, 1), (78902, 1), (78906, 2), (78907, 2), (78909, 1), (78910, 1), (78911, 1), (78913, 2), (78914, 2), (78917, 1), (78918, 1), (78919, 1), (78926, 1), (78927, 1), (78929, 2), (78931, 2), (78933, 1), (78934, 1), (78935, 1), (78937, 4), (78941, 1), (78942, 1), (78943, 1), (78946, 2), (78947, 2), (78949, 1), (78951, 1), (78953, 2), (78955, 2), (78958, 1), (78959, 3), (78965, 1), (78967, 3), (78969, 2), (78973, 1), (78974, 1), (78977, 2), (78981, 1), (78982, 1), (78983, 1), (78985, 2), (78989, 1), (78990, 1), (78991, 1), (78994, 2), (78995, 2), (78997, 3), (78998, 1), (78999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero395F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos395F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck395F

#print axioms MonskyCheck395F.sel_zero395F
#print axioms MonskyCheck395F.sel_pos395F
