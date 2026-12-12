/-
  bsd/MonskyCheck160F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 31801 ≤ n ≤ 32000, the lists of
  bsd/MonskyCheck160, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero160F   s₂(n) = 0 for every n in zeroList
    sel_pos160F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck160F
open MonskyCheck MonskyFast

def zeroList : List Nat := [31802, 31803, 31810, 31819, 31835, 31843, 31859, 31866, 31881, 31883, 31889, 31891, 31907, 31922, 31929, 31938, 31946, 31953, 31954, 31955, 31962, 31963, 31970, 31978, 31994]
def posList : List (Nat × Nat) := [(31805, 3), (31807, 3), (31809, 2), (31811, 2), (31813, 3), (31814, 1), (31817, 2), (31818, 2), (31821, 1), (31822, 1), (31826, 2), (31829, 1), (31830, 1), (31831, 1), (31834, 2), (31837, 1), (31838, 1), (31839, 1), (31841, 2), (31845, 1), (31846, 1), (31847, 1), (31849, 2), (31853, 1), (31854, 1), (31855, 1), (31857, 2), (31858, 4), (31861, 1), (31862, 3), (31863, 1), (31865, 2), (31867, 2), (31870, 1), (31871, 1), (31873, 2), (31874, 2), (31877, 1), (31879, 1), (31882, 2), (31885, 1), (31886, 1), (31890, 2), (31893, 1), (31894, 1), (31895, 1), (31897, 2), (31898, 2), (31901, 3), (31902, 1), (31903, 1), (31906, 2), (31909, 1), (31910, 1), (31911, 1), (31913, 2), (31915, 2), (31917, 1), (31918, 1), (31919, 1), (31921, 2), (31926, 1), (31927, 3), (31930, 2), (31931, 2), (31933, 1), (31934, 1), (31935, 1), (31937, 2), (31942, 1), (31943, 3), (31945, 2), (31947, 2), (31949, 1), (31951, 1), (31957, 1), (31961, 2), (31965, 1), (31966, 1), (31967, 1), (31969, 2), (31971, 2), (31973, 1), (31979, 2), (31981, 1), (31982, 1), (31983, 1), (31985, 2), (31987, 2), (31989, 1), (31990, 1), (31991, 1), (31993, 2), (31998, 1), (31999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero160F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos160F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck160F

#print axioms MonskyCheck160F.sel_zero160F
#print axioms MonskyCheck160F.sel_pos160F
