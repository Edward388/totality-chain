/-
  bsd/MonskyCheck80F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 15801 ≤ n ≤ 16000, the lists of
  bsd/MonskyCheck80, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero80F   s₂(n) = 0 for every n in zeroList
    sel_pos80F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck80F
open MonskyCheck MonskyFast

def zeroList : List Nat := [15801, 15802, 15803, 15810, 15818, 15819, 15835, 15859, 15865, 15866, 15873, 15882, 15891, 15898, 15906, 15907, 15915, 15922, 15923, 15938, 15945, 15947, 15954, 15961, 15963, 15969, 15970, 15971, 15985, 15994, 15995]
def posList : List (Nat × Nat) := [(15805, 3), (15806, 3), (15807, 1), (15809, 2), (15811, 2), (15814, 1), (15815, 1), (15817, 2), (15821, 1), (15823, 1), (15826, 2), (15829, 1), (15830, 1), (15833, 2), (15834, 2), (15837, 1), (15838, 1), (15839, 3), (15841, 2), (15843, 2), (15845, 3), (15846, 1), (15847, 1), (15853, 1), (15854, 1), (15855, 1), (15857, 2), (15861, 1), (15862, 1), (15863, 1), (15869, 1), (15871, 1), (15874, 2), (15877, 1), (15878, 3), (15879, 1), (15881, 2), (15883, 2), (15887, 1), (15889, 2), (15890, 2), (15893, 1), (15897, 2), (15899, 2), (15901, 1), (15902, 1), (15905, 2), (15909, 1), (15910, 1), (15911, 1), (15913, 2), (15914, 2), (15917, 1), (15918, 1), (15919, 1), (15926, 1), (15927, 1), (15929, 4), (15931, 2), (15933, 1), (15934, 3), (15935, 1), (15937, 2), (15941, 1), (15942, 1), (15943, 1), (15946, 2), (15949, 3), (15951, 1), (15953, 2), (15955, 2), (15958, 1), (15959, 1), (15962, 2), (15965, 1), (15967, 1), (15973, 1), (15977, 2), (15978, 2), (15981, 1), (15982, 1), (15983, 1), (15986, 2), (15989, 1), (15990, 1), (15991, 1), (15997, 1), (15998, 1), (15999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero80F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos80F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck80F

#print axioms MonskyCheck80F.sel_zero80F
#print axioms MonskyCheck80F.sel_pos80F
