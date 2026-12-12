/-
  bsd/MonskyCheck60F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 11801 ≤ n ≤ 12000, the lists of
  bsd/MonskyCheck60, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero60F   s₂(n) = 0 for every n in zeroList
    sel_pos60F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck60F
open MonskyCheck MonskyFast

def zeroList : List Nat := [11802, 11803, 11810, 11818, 11827, 11841, 11851, 11867, 11874, 11882, 11883, 11890, 11899, 11915, 11921, 11922, 11923, 11930, 11931, 11939, 11946, 11954, 11955, 11962, 11971, 11986, 11987, 11993, 11994]
def posList : List (Nat × Nat) := [(11801, 2), (11805, 1), (11806, 1), (11807, 1), (11811, 2), (11813, 1), (11814, 1), (11815, 1), (11819, 2), (11821, 1), (11822, 3), (11823, 1), (11829, 1), (11831, 1), (11833, 2), (11834, 2), (11837, 1), (11838, 1), (11839, 1), (11842, 2), (11843, 2), (11845, 1), (11846, 1), (11847, 1), (11854, 1), (11855, 1), (11857, 2), (11859, 2), (11861, 1), (11863, 1), (11865, 2), (11866, 2), (11869, 1), (11870, 1), (11873, 2), (11877, 1), (11878, 1), (11879, 1), (11885, 1), (11886, 1), (11887, 1), (11891, 2), (11893, 1), (11894, 3), (11895, 1), (11897, 2), (11901, 1), (11902, 1), (11903, 1), (11905, 2), (11906, 2), (11909, 1), (11910, 1), (11911, 1), (11914, 2), (11917, 3), (11918, 1), (11919, 1), (11926, 3), (11927, 1), (11929, 2), (11933, 1), (11935, 1), (11937, 2), (11938, 2), (11941, 1), (11942, 1), (11945, 2), (11947, 2), (11949, 1), (11951, 1), (11953, 2), (11957, 1), (11958, 3), (11959, 1), (11963, 2), (11965, 1), (11966, 3), (11967, 1), (11969, 2), (11973, 1), (11974, 1), (11977, 2), (11978, 2), (11981, 1), (11982, 1), (11983, 1), (11985, 2), (11989, 1), (11990, 1), (11991, 1), (11995, 2), (11998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero60F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos60F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck60F

#print axioms MonskyCheck60F.sel_zero60F
#print axioms MonskyCheck60F.sel_pos60F
