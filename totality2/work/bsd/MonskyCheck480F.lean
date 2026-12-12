/-
  bsd/MonskyCheck480F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 95801 ≤ n ≤ 96000, the lists of
  bsd/MonskyCheck480, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero480F   s₂(n) = 0 for every n in zeroList
    sel_pos480F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck480F
open MonskyCheck MonskyFast

def zeroList : List Nat := [95802, 95803, 95819, 95826, 95827, 95834, 95835, 95842, 95866, 95883, 95889, 95890, 95891, 95898, 95915, 95923, 95937, 95946, 95947, 95955, 95962, 95963, 95969, 95971, 95978, 95986, 95987, 95993, 95995]
def posList : List (Nat × Nat) := [(95801, 2), (95806, 1), (95807, 1), (95809, 2), (95810, 2), (95811, 2), (95813, 1), (95815, 1), (95818, 2), (95821, 1), (95822, 1), (95829, 1), (95831, 1), (95833, 2), (95837, 1), (95838, 1), (95839, 3), (95843, 2), (95845, 3), (95846, 1), (95847, 1), (95849, 2), (95851, 2), (95853, 1), (95854, 1), (95855, 1), (95857, 2), (95858, 2), (95861, 3), (95862, 1), (95863, 1), (95865, 2), (95867, 2), (95869, 1), (95870, 1), (95871, 1), (95873, 2), (95878, 1), (95879, 1), (95881, 2), (95882, 2), (95885, 1), (95887, 1), (95894, 1), (95897, 2), (95899, 2), (95901, 1), (95902, 1), (95903, 1), (95905, 2), (95906, 2), (95907, 2), (95909, 1), (95910, 1), (95911, 1), (95914, 2), (95917, 1), (95918, 1), (95919, 1), (95921, 2), (95926, 1), (95927, 1), (95929, 2), (95930, 2), (95933, 1), (95934, 1), (95935, 1), (95938, 2), (95939, 2), (95941, 3), (95943, 1), (95945, 2), (95951, 1), (95954, 2), (95957, 1), (95959, 1), (95961, 2), (95965, 1), (95966, 1), (95970, 2), (95973, 1), (95974, 1), (95977, 2), (95979, 2), (95981, 3), (95982, 1), (95983, 1), (95989, 1), (95990, 1), (95997, 1), (95998, 3), (95999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero480F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos480F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck480F

#print axioms MonskyCheck480F.sel_zero480F
#print axioms MonskyCheck480F.sel_pos480F
