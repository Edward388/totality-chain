/-
  bsd/MonskyCheck800F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 159801 ≤ n ≤ 160000, the lists of
  bsd/MonskyCheck800, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero800F   s₂(n) = 0 for every n in zeroList
    sel_pos800F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck800F
open MonskyCheck MonskyFast

def zeroList : List Nat := [159801, 159802, 159810, 159811, 159818, 159826, 159834, 159835, 159842, 159859, 159866, 159873, 159882, 159890, 159891, 159897, 159898, 159899, 159906, 159907, 159914, 159929, 159931, 159938, 159945, 159946, 159947, 159954, 159961, 159963, 159969, 159971, 159979, 159987, 159994]
def posList : List (Nat × Nat) := [(159803, 4), (159805, 3), (159806, 1), (159807, 1), (159809, 2), (159814, 1), (159815, 1), (159819, 2), (159821, 1), (159823, 1), (159827, 2), (159829, 3), (159830, 1), (159833, 2), (159837, 1), (159839, 1), (159843, 2), (159845, 1), (159846, 3), (159847, 1), (159851, 2), (159853, 1), (159854, 1), (159855, 1), (159857, 2), (159861, 1), (159862, 3), (159863, 1), (159865, 2), (159869, 1), (159871, 1), (159877, 3), (159878, 1), (159879, 1), (159881, 2), (159883, 2), (159886, 1), (159889, 4), (159893, 1), (159895, 1), (159901, 3), (159902, 1), (159905, 2), (159909, 1), (159910, 1), (159911, 1), (159913, 2), (159915, 2), (159917, 1), (159918, 1), (159919, 3), (159922, 2), (159926, 1), (159927, 1), (159933, 1), (159934, 1), (159935, 1), (159937, 2), (159941, 1), (159942, 1), (159943, 1), (159949, 1), (159951, 1), (159955, 2), (159958, 1), (159959, 3), (159965, 1), (159967, 1), (159970, 2), (159973, 1), (159974, 1), (159977, 2), (159978, 2), (159981, 1), (159982, 1), (159983, 1), (159986, 2), (159989, 1), (159990, 1), (159991, 1), (159995, 2), (159997, 1), (159998, 1), (159999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero800F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos800F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck800F

#print axioms MonskyCheck800F.sel_zero800F
#print axioms MonskyCheck800F.sel_pos800F
