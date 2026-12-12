/-
  bsd/MonskyCheck390F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 77801 ≤ n ≤ 78000, the lists of
  bsd/MonskyCheck390, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero390F   s₂(n) = 0 for every n in zeroList
    sel_pos390F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck390F
open MonskyCheck MonskyFast

def zeroList : List Nat := [77802, 77810, 77811, 77817, 77818, 77826, 77834, 77835, 77843, 77851, 77858, 77865, 77866, 77867, 77873, 77874, 77881, 77882, 77883, 77889, 77890, 77899, 77915, 77921, 77923, 77930, 77939, 77955, 77970, 77978, 77987]
def posList : List (Nat × Nat) := [(77801, 2), (77806, 1), (77807, 1), (77809, 2), (77813, 1), (77815, 1), (77819, 2), (77821, 1), (77822, 3), (77827, 2), (77829, 1), (77830, 1), (77831, 1), (77833, 2), (77837, 3), (77838, 1), (77839, 1), (77842, 2), (77845, 3), (77846, 1), (77847, 1), (77849, 2), (77853, 1), (77854, 1), (77855, 1), (77857, 4), (77862, 1), (77863, 1), (77869, 1), (77870, 1), (77871, 1), (77878, 1), (77879, 3), (77885, 1), (77887, 3), (77891, 2), (77893, 1), (77894, 1), (77897, 2), (77898, 2), (77901, 3), (77902, 1), (77903, 3), (77905, 2), (77906, 2), (77907, 2), (77911, 1), (77914, 2), (77917, 1), (77918, 1), (77919, 1), (77926, 1), (77927, 1), (77929, 2), (77933, 1), (77934, 1), (77935, 1), (77937, 2), (77938, 2), (77941, 1), (77942, 1), (77943, 1), (77945, 2), (77946, 2), (77947, 2), (77951, 1), (77953, 2), (77954, 2), (77957, 1), (77961, 2), (77962, 2), (77963, 2), (77965, 1), (77966, 3), (77969, 2), (77971, 2), (77973, 3), (77974, 1), (77977, 2), (77979, 2), (77981, 1), (77982, 1), (77983, 1), (77986, 2), (77989, 1), (77990, 1), (77991, 1), (77993, 2), (77995, 2), (77997, 1), (77998, 1), (77999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero390F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos390F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck390F

#print axioms MonskyCheck390F.sel_zero390F
#print axioms MonskyCheck390F.sel_pos390F
