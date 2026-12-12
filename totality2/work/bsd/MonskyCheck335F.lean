/-
  bsd/MonskyCheck335F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 66801 ≤ n ≤ 67000, the lists of
  bsd/MonskyCheck335, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero335F   s₂(n) = 0 for every n in zeroList
    sel_pos335F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck335F
open MonskyCheck MonskyFast

def zeroList : List Nat := [66801, 66826, 66835, 66842, 66849, 66851, 66866, 66873, 66883, 66891, 66907, 66921, 66922, 66923, 66930, 66931, 66937, 66938, 66939, 66945, 66946, 66947, 66955, 66970, 66971, 66979, 66986, 66994]
def posList : List (Nat × Nat) := [(66802, 2), (66803, 2), (66805, 3), (66806, 1), (66809, 2), (66810, 2), (66811, 2), (66813, 1), (66814, 1), (66815, 1), (66817, 2), (66818, 2), (66819, 2), (66821, 1), (66822, 1), (66823, 1), (66827, 2), (66829, 1), (66830, 3), (66831, 1), (66833, 2), (66837, 1), (66838, 1), (66839, 3), (66841, 2), (66845, 3), (66846, 1), (66847, 1), (66853, 1), (66854, 1), (66855, 1), (66857, 2), (66858, 2), (66859, 2), (66862, 1), (66863, 1), (66865, 2), (66867, 2), (66869, 1), (66871, 1), (66874, 2), (66877, 1), (66878, 3), (66881, 2), (66882, 2), (66886, 1), (66887, 1), (66889, 2), (66890, 2), (66893, 1), (66894, 1), (66895, 1), (66898, 2), (66899, 2), (66901, 1), (66902, 3), (66903, 1), (66905, 2), (66909, 1), (66910, 1), (66911, 1), (66914, 2), (66917, 3), (66918, 3), (66919, 1), (66926, 1), (66927, 1), (66929, 2), (66935, 1), (66941, 1), (66943, 1), (66949, 1), (66953, 2), (66954, 2), (66957, 1), (66958, 1), (66959, 1), (66961, 2), (66962, 2), (66963, 2), (66965, 1), (66966, 3), (66967, 1), (66973, 1), (66974, 1), (66977, 2), (66981, 1), (66982, 3), (66985, 2), (66989, 1), (66990, 1), (66991, 1), (66993, 2), (66995, 2), (66997, 1), (66998, 1), (66999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero335F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos335F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck335F

#print axioms MonskyCheck335F.sel_zero335F
#print axioms MonskyCheck335F.sel_pos335F
