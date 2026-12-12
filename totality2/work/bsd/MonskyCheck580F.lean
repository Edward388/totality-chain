/-
  bsd/MonskyCheck580F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 115801 ≤ n ≤ 116000, the lists of
  bsd/MonskyCheck580, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero580F   s₂(n) = 0 for every n in zeroList
    sel_pos580F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck580F
open MonskyCheck MonskyFast

def zeroList : List Nat := [115802, 115809, 115811, 115817, 115818, 115819, 115826, 115827, 115833, 115834, 115835, 115841, 115858, 115859, 115882, 115883, 115890, 115891, 115898, 115905, 115907, 115915, 115922, 115923, 115930, 115931, 115939, 115946, 115953, 115955, 115963, 115970, 115971, 115977, 115978, 115979, 115986, 115987]
def posList : List (Nat × Nat) := [(115801, 4), (115805, 1), (115806, 1), (115807, 1), (115810, 2), (115813, 1), (115814, 1), (115815, 1), (115822, 1), (115823, 1), (115829, 1), (115831, 1), (115837, 1), (115838, 1), (115842, 2), (115843, 2), (115845, 1), (115846, 1), (115847, 1), (115849, 2), (115853, 1), (115854, 1), (115855, 3), (115861, 1), (115862, 3), (115863, 1), (115865, 2), (115867, 2), (115869, 1), (115870, 1), (115871, 1), (115873, 2), (115874, 2), (115877, 1), (115878, 3), (115879, 1), (115886, 1), (115887, 1), (115894, 1), (115895, 1), (115897, 2), (115899, 2), (115901, 1), (115903, 1), (115906, 2), (115909, 1), (115910, 1), (115913, 2), (115914, 2), (115917, 1), (115919, 1), (115921, 2), (115927, 1), (115933, 1), (115935, 1), (115937, 2), (115941, 1), (115942, 1), (115945, 2), (115949, 1), (115951, 1), (115954, 2), (115957, 3), (115958, 1), (115959, 1), (115961, 2), (115962, 2), (115966, 1), (115967, 3), (115969, 2), (115973, 1), (115981, 1), (115982, 1), (115985, 2), (115990, 1), (115991, 1), (115993, 2), (115994, 2), (115995, 2), (115997, 1), (115998, 1), (115999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero580F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos580F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck580F

#print axioms MonskyCheck580F.sel_zero580F
#print axioms MonskyCheck580F.sel_pos580F
