/-
  bsd/MonskyCheck70F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 13801 ≤ n ≤ 14000, the lists of
  bsd/MonskyCheck70, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero70F   s₂(n) = 0 for every n in zeroList
    sel_pos70F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck70F
open MonskyCheck MonskyFast

def zeroList : List Nat := [13802, 13809, 13810, 13811, 13827, 13834, 13835, 13843, 13849, 13859, 13865, 13866, 13881, 13882, 13883, 13891, 13898, 13899, 13907, 13929, 13931, 13937, 13939, 13946, 13947, 13953, 13962, 13963, 13970, 13987, 13994]
def posList : List (Nat × Nat) := [(13801, 2), (13803, 2), (13805, 1), (13807, 1), (13813, 1), (13814, 1), (13817, 4), (13819, 2), (13821, 1), (13822, 1), (13823, 3), (13826, 2), (13829, 1), (13830, 1), (13831, 1), (13837, 3), (13838, 1), (13839, 1), (13841, 2), (13845, 1), (13846, 1), (13847, 1), (13853, 1), (13854, 1), (13855, 1), (13857, 2), (13861, 1), (13862, 1), (13863, 1), (13870, 1), (13871, 1), (13873, 2), (13874, 2), (13877, 1), (13879, 1), (13885, 1), (13886, 1), (13889, 2), (13890, 2), (13893, 1), (13894, 1), (13895, 1), (13897, 2), (13901, 1), (13902, 1), (13903, 1), (13906, 4), (13909, 1), (13910, 1), (13911, 1), (13913, 2), (13917, 1), (13918, 1), (13919, 1), (13921, 2), (13922, 2), (13926, 3), (13927, 1), (13930, 2), (13933, 1), (13934, 1), (13935, 1), (13938, 2), (13942, 1), (13943, 1), (13945, 2), (13949, 1), (13951, 1), (13954, 2), (13955, 2), (13957, 1), (13958, 1), (13961, 2), (13966, 1), (13967, 1), (13969, 2), (13971, 2), (13973, 3), (13974, 1), (13978, 2), (13979, 2), (13981, 1), (13982, 1), (13983, 1), (13985, 2), (13989, 1), (13990, 1), (13991, 1), (13993, 2), (13997, 1), (13998, 1), (13999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero70F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos70F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck70F

#print axioms MonskyCheck70F.sel_zero70F
#print axioms MonskyCheck70F.sel_pos70F
