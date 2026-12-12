/-
  bsd/MonskyCheck865F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 172801 ≤ n ≤ 173000, the lists of
  bsd/MonskyCheck865, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero865F   s₂(n) = 0 for every n in zeroList
    sel_pos865F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck865F
open MonskyCheck MonskyFast

def zeroList : List Nat := [172810, 172811, 172817, 172819, 172826, 172833, 172835, 172841, 172842, 172843, 172857, 172858, 172859, 172867, 172874, 172883, 172889, 172891, 172898, 172905, 172906, 172913, 172914, 172915, 172922, 172923, 172930, 172931, 172938, 172946, 172954, 172963, 172977, 172978, 172987, 172994, 172995]
def posList : List (Nat × Nat) := [(172801, 2), (172802, 2), (172803, 2), (172805, 1), (172806, 1), (172807, 1), (172813, 3), (172814, 3), (172815, 1), (172821, 1), (172829, 1), (172830, 1), (172831, 1), (172834, 2), (172837, 1), (172838, 3), (172839, 1), (172846, 1), (172847, 1), (172849, 2), (172851, 2), (172853, 1), (172855, 1), (172861, 1), (172862, 1), (172865, 2), (172866, 2), (172869, 1), (172870, 1), (172871, 1), (172873, 2), (172877, 1), (172878, 1), (172879, 3), (172882, 2), (172885, 1), (172886, 1), (172893, 3), (172894, 1), (172895, 3), (172897, 2), (172901, 3), (172902, 1), (172903, 1), (172907, 2), (172910, 1), (172911, 1), (172918, 1), (172927, 1), (172929, 2), (172933, 1), (172934, 1), (172937, 2), (172939, 2), (172941, 1), (172942, 1), (172943, 1), (172945, 2), (172947, 2), (172949, 1), (172951, 1), (172955, 2), (172957, 1), (172958, 3), (172959, 1), (172961, 4), (172965, 1), (172966, 1), (172967, 1), (172969, 2), (172973, 1), (172974, 1), (172979, 2), (172981, 1), (172982, 1), (172985, 2), (172986, 2), (172990, 1), (172991, 1), (172993, 2), (172997, 1), (172999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero865F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos865F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck865F

#print axioms MonskyCheck865F.sel_zero865F
#print axioms MonskyCheck865F.sel_pos865F
