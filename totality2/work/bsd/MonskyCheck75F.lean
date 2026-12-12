/-
  bsd/MonskyCheck75F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 14801 ≤ n ≤ 15000, the lists of
  bsd/MonskyCheck75, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero75F   s₂(n) = 0 for every n in zeroList
    sel_pos75F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck75F
open MonskyCheck MonskyFast

def zeroList : List Nat := [14802, 14809, 14811, 14817, 14819, 14826, 14827, 14833, 14842, 14843, 14851, 14857, 14858, 14867, 14873, 14874, 14891, 14899, 14921, 14923, 14930, 14937, 14939, 14947, 14953, 14954, 14955, 14961, 14963, 14970, 14971, 14986, 14987, 14993]
def posList : List (Nat × Nat) := [(14803, 2), (14806, 1), (14807, 3), (14810, 2), (14813, 1), (14815, 1), (14818, 2), (14821, 1), (14822, 1), (14829, 1), (14830, 1), (14831, 1), (14834, 2), (14835, 2), (14837, 1), (14838, 3), (14839, 1), (14845, 3), (14846, 1), (14849, 2), (14853, 1), (14854, 1), (14855, 1), (14861, 1), (14862, 1), (14863, 3), (14865, 2), (14866, 2), (14869, 1), (14870, 1), (14871, 1), (14878, 1), (14879, 1), (14881, 2), (14882, 2), (14885, 1), (14887, 1), (14889, 2), (14890, 2), (14893, 3), (14894, 1), (14897, 2), (14898, 2), (14901, 1), (14902, 1), (14903, 3), (14905, 2), (14906, 2), (14907, 2), (14909, 1), (14910, 1), (14911, 1), (14914, 2), (14915, 2), (14917, 1), (14918, 1), (14919, 1), (14926, 1), (14927, 1), (14929, 2), (14933, 3), (14934, 3), (14935, 1), (14938, 2), (14941, 1), (14942, 1), (14943, 1), (14946, 2), (14951, 1), (14957, 1), (14959, 3), (14962, 2), (14965, 3), (14966, 1), (14969, 2), (14973, 1), (14974, 1), (14977, 2), (14978, 2), (14979, 2), (14981, 1), (14982, 1), (14983, 1), (14989, 3), (14990, 1), (14991, 1), (14995, 2), (14997, 1), (14998, 1), (14999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero75F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos75F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck75F

#print axioms MonskyCheck75F.sel_zero75F
#print axioms MonskyCheck75F.sel_pos75F
