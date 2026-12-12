/-
  bsd/MonskyCheck135F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 26801 ≤ n ≤ 27000, the lists of
  bsd/MonskyCheck135, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero135F   s₂(n) = 0 for every n in zeroList
    sel_pos135F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck135F
open MonskyCheck MonskyFast

def zeroList : List Nat := [26817, 26841, 26842, 26851, 26857, 26858, 26867, 26873, 26889, 26891, 26898, 26899, 26907, 26913, 26915, 26922, 26923, 26930, 26938, 26947, 26954, 26961, 26962, 26963, 26971, 26987, 26994]
def posList : List (Nat × Nat) := [(26801, 2), (26805, 1), (26806, 1), (26807, 1), (26809, 2), (26810, 2), (26813, 1), (26814, 1), (26815, 3), (26818, 2), (26819, 2), (26821, 1), (26822, 1), (26823, 1), (26826, 2), (26827, 2), (26830, 1), (26831, 3), (26833, 2), (26834, 2), (26835, 2), (26837, 1), (26839, 1), (26843, 2), (26845, 1), (26846, 1), (26849, 2), (26853, 1), (26854, 1), (26855, 3), (26859, 2), (26861, 1), (26863, 1), (26866, 2), (26869, 1), (26870, 1), (26878, 1), (26879, 1), (26881, 2), (26882, 2), (26885, 1), (26886, 1), (26887, 1), (26890, 2), (26893, 1), (26894, 1), (26895, 1), (26897, 2), (26902, 1), (26903, 1), (26905, 2), (26906, 2), (26909, 1), (26911, 3), (26914, 2), (26917, 1), (26918, 1), (26921, 2), (26926, 1), (26927, 1), (26929, 2), (26931, 2), (26933, 1), (26935, 1), (26939, 2), (26941, 3), (26942, 1), (26943, 1), (26945, 2), (26949, 1), (26951, 1), (26953, 2), (26957, 1), (26958, 1), (26959, 1), (26965, 1), (26966, 1), (26967, 1), (26969, 2), (26970, 2), (26974, 1), (26977, 2), (26978, 2), (26981, 1), (26985, 2), (26986, 2), (26989, 3), (26990, 1), (26993, 2), (26995, 2), (26997, 1), (26998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero135F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos135F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck135F

#print axioms MonskyCheck135F.sel_zero135F
#print axioms MonskyCheck135F.sel_pos135F
