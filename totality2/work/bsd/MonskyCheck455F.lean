/-
  bsd/MonskyCheck455F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 90801 ≤ n ≤ 91000, the lists of
  bsd/MonskyCheck455, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero455F   s₂(n) = 0 for every n in zeroList
    sel_pos455F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck455F
open MonskyCheck MonskyFast

def zeroList : List Nat := [90802, 90803, 90818, 90826, 90834, 90843, 90849, 90858, 90890, 90897, 90907, 90914, 90921, 90930, 90931, 90937, 90946, 90947, 90953, 90969, 90970, 90971, 90978, 90979, 90986, 90987]
def posList : List (Nat × Nat) := [(90805, 1), (90806, 1), (90807, 1), (90809, 2), (90811, 2), (90813, 1), (90814, 3), (90815, 3), (90817, 2), (90821, 1), (90822, 1), (90823, 1), (90827, 2), (90829, 3), (90830, 1), (90831, 1), (90833, 2), (90835, 2), (90838, 3), (90839, 1), (90841, 2), (90842, 2), (90845, 3), (90847, 1), (90851, 2), (90853, 1), (90854, 1), (90857, 2), (90859, 2), (90861, 1), (90862, 1), (90863, 1), (90865, 2), (90866, 2), (90867, 2), (90869, 3), (90870, 1), (90874, 2), (90877, 1), (90878, 1), (90879, 1), (90881, 2), (90883, 2), (90885, 1), (90886, 1), (90887, 1), (90889, 4), (90893, 1), (90894, 1), (90898, 2), (90899, 2), (90901, 1), (90902, 3), (90903, 3), (90905, 2), (90906, 2), (90910, 1), (90911, 1), (90913, 2), (90915, 2), (90917, 1), (90919, 1), (90923, 2), (90926, 1), (90929, 2), (90933, 1), (90934, 1), (90935, 1), (90938, 2), (90939, 2), (90941, 1), (90942, 1), (90943, 1), (90949, 1), (90951, 1), (90955, 2), (90957, 1), (90958, 1), (90959, 1), (90961, 2), (90962, 2), (90965, 1), (90966, 1), (90967, 3), (90973, 3), (90974, 1), (90977, 2), (90982, 1), (90983, 1), (90985, 2), (90989, 1), (90991, 1), (90994, 2), (90995, 2), (90997, 1), (90998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero455F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos455F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck455F

#print axioms MonskyCheck455F.sel_zero455F
#print axioms MonskyCheck455F.sel_pos455F
