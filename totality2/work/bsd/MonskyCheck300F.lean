/-
  bsd/MonskyCheck300F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 59801 ≤ n ≤ 60000, the lists of
  bsd/MonskyCheck300, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero300F   s₂(n) = 0 for every n in zeroList
    sel_pos300F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck300F
open MonskyCheck MonskyFast

def zeroList : List Nat := [59802, 59810, 59811, 59819, 59834, 59835, 59851, 59866, 59873, 59874, 59882, 59883, 59889, 59890, 59898, 59907, 59914, 59915, 59923, 59937, 59955, 59961, 59962, 59963, 59969, 59970, 59971, 59978, 59987]
def posList : List (Nat × Nat) := [(59801, 2), (59803, 2), (59806, 3), (59807, 1), (59809, 2), (59813, 1), (59815, 1), (59817, 2), (59818, 2), (59821, 1), (59822, 1), (59827, 2), (59830, 1), (59831, 1), (59833, 2), (59837, 3), (59838, 1), (59839, 1), (59842, 2), (59843, 2), (59845, 3), (59846, 1), (59847, 1), (59849, 4), (59853, 1), (59854, 1), (59855, 1), (59857, 2), (59861, 1), (59862, 1), (59863, 1), (59865, 2), (59867, 2), (59869, 1), (59870, 1), (59871, 1), (59879, 1), (59881, 2), (59885, 1), (59887, 1), (59891, 2), (59893, 3), (59894, 1), (59897, 4), (59899, 2), (59901, 1), (59902, 1), (59903, 1), (59905, 2), (59906, 2), (59909, 1), (59910, 1), (59911, 1), (59917, 1), (59918, 1), (59919, 1), (59921, 2), (59929, 2), (59930, 2), (59933, 3), (59934, 1), (59935, 1), (59938, 2), (59939, 2), (59941, 1), (59942, 3), (59943, 1), (59945, 2), (59946, 2), (59947, 2), (59951, 1), (59953, 2), (59954, 2), (59957, 1), (59959, 3), (59965, 1), (59966, 1), (59973, 1), (59974, 1), (59977, 2), (59979, 2), (59981, 1), (59982, 1), (59983, 1), (59986, 2), (59989, 1), (59990, 1), (59991, 1), (59993, 2), (59997, 3), (59998, 1), (59999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero300F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos300F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck300F

#print axioms MonskyCheck300F.sel_zero300F
#print axioms MonskyCheck300F.sel_pos300F
