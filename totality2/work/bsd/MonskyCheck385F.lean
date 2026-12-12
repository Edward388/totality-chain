/-
  bsd/MonskyCheck385F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 76801 ≤ n ≤ 77000, the lists of
  bsd/MonskyCheck385, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero385F   s₂(n) = 0 for every n in zeroList
    sel_pos385F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck385F
open MonskyCheck MonskyFast

def zeroList : List Nat := [76802, 76803, 76809, 76818, 76819, 76841, 76849, 76858, 76859, 76866, 76882, 76883, 76897, 76906, 76907, 76915, 76922, 76929, 76931, 76938, 76939, 76953, 76963, 76969, 76978]
def posList : List (Nat × Nat) := [(76801, 2), (76805, 3), (76807, 1), (76810, 2), (76811, 2), (76813, 1), (76814, 3), (76817, 2), (76821, 1), (76822, 1), (76823, 1), (76826, 2), (76827, 2), (76829, 1), (76830, 1), (76831, 1), (76834, 2), (76837, 1), (76838, 1), (76839, 1), (76843, 4), (76845, 1), (76846, 1), (76847, 1), (76853, 1), (76854, 1), (76855, 3), (76857, 2), (76861, 3), (76862, 1), (76863, 1), (76865, 2), (76867, 2), (76870, 1), (76871, 1), (76873, 2), (76877, 1), (76879, 1), (76885, 1), (76886, 1), (76889, 2), (76890, 2), (76891, 2), (76894, 1), (76898, 2), (76899, 2), (76901, 1), (76902, 1), (76903, 1), (76909, 1), (76910, 1), (76911, 1), (76913, 2), (76917, 1), (76918, 1), (76919, 1), (76921, 2), (76926, 1), (76927, 1), (76933, 1), (76934, 1), (76935, 1), (76937, 2), (76942, 1), (76943, 1), (76945, 2), (76946, 2), (76947, 2), (76949, 1), (76951, 1), (76954, 2), (76955, 2), (76957, 3), (76958, 3), (76961, 2), (76962, 2), (76965, 1), (76966, 1), (76967, 1), (76970, 2), (76971, 2), (76973, 1), (76974, 1), (76981, 1), (76982, 1), (76983, 1), (76985, 4), (76987, 2), (76989, 1), (76990, 1), (76991, 1), (76993, 2), (76994, 4), (76997, 3), (76998, 1), (76999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero385F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos385F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck385F

#print axioms MonskyCheck385F.sel_zero385F
#print axioms MonskyCheck385F.sel_pos385F
