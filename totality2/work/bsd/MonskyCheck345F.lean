/-
  bsd/MonskyCheck345F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 68801 ≤ n ≤ 69000, the lists of
  bsd/MonskyCheck345, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero345F   s₂(n) = 0 for every n in zeroList
    sel_pos345F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck345F
open MonskyCheck MonskyFast

def zeroList : List Nat := [68801, 68802, 68811, 68818, 68819, 68842, 68858, 68867, 68874, 68882, 68883, 68889, 68891, 68898, 68899, 68906, 68915, 68923, 68929, 68930, 68937, 68938, 68946, 68947, 68955, 68961, 68963, 68978, 68986]
def posList : List (Nat × Nat) := [(68803, 2), (68806, 1), (68807, 1), (68809, 2), (68810, 2), (68813, 1), (68815, 1), (68817, 2), (68821, 1), (68822, 1), (68826, 2), (68827, 2), (68829, 1), (68830, 1), (68831, 1), (68833, 2), (68834, 2), (68835, 2), (68837, 1), (68838, 1), (68839, 5), (68843, 2), (68846, 1), (68847, 3), (68851, 2), (68853, 1), (68854, 1), (68855, 1), (68857, 2), (68861, 1), (68862, 1), (68863, 1), (68865, 2), (68866, 2), (68869, 1), (68870, 1), (68871, 1), (68873, 2), (68878, 1), (68879, 1), (68881, 2), (68885, 1), (68887, 1), (68893, 1), (68897, 2), (68901, 1), (68902, 1), (68903, 1), (68905, 2), (68907, 2), (68909, 1), (68910, 1), (68911, 1), (68914, 2), (68917, 1), (68918, 3), (68919, 1), (68926, 1), (68927, 1), (68933, 3), (68934, 1), (68935, 1), (68939, 2), (68941, 1), (68942, 1), (68945, 2), (68953, 2), (68954, 2), (68957, 1), (68959, 1), (68965, 1), (68966, 1), (68969, 2), (68971, 2), (68973, 1), (68974, 1), (68977, 2), (68979, 2), (68981, 1), (68982, 3), (68983, 1), (68987, 2), (68989, 1), (68990, 1), (68991, 1), (68993, 2), (68995, 2), (68997, 1), (68998, 1), (68999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero345F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos345F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck345F

#print axioms MonskyCheck345F.sel_zero345F
#print axioms MonskyCheck345F.sel_pos345F
