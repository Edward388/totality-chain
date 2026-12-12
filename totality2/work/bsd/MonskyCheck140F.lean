/-
  bsd/MonskyCheck140F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 27801 ≤ n ≤ 28000, the lists of
  bsd/MonskyCheck140, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero140F   s₂(n) = 0 for every n in zeroList
    sel_pos140F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck140F
open MonskyCheck MonskyFast

def zeroList : List Nat := [27802, 27803, 27818, 27827, 27834, 27835, 27841, 27843, 27849, 27851, 27858, 27859, 27866, 27874, 27883, 27890, 27899, 27906, 27907, 27914, 27923, 27929, 27931, 27937, 27938, 27939, 27947, 27962, 27969, 27970, 27971, 27978, 27993, 27994]
def posList : List (Nat × Nat) := [(27805, 1), (27806, 1), (27807, 1), (27809, 2), (27811, 2), (27813, 3), (27814, 1), (27815, 1), (27817, 2), (27821, 1), (27822, 1), (27823, 1), (27826, 2), (27829, 1), (27831, 1), (27833, 2), (27838, 1), (27839, 1), (27842, 2), (27845, 3), (27847, 1), (27853, 1), (27854, 1), (27857, 2), (27861, 1), (27862, 1), (27863, 1), (27865, 2), (27867, 2), (27870, 1), (27871, 1), (27877, 1), (27878, 1), (27879, 1), (27886, 1), (27887, 1), (27893, 1), (27894, 1), (27895, 1), (27897, 2), (27898, 2), (27901, 1), (27902, 1), (27903, 1), (27905, 2), (27910, 1), (27911, 1), (27913, 2), (27915, 2), (27917, 1), (27919, 1), (27921, 2), (27922, 2), (27926, 1), (27933, 1), (27934, 1), (27935, 3), (27941, 1), (27942, 3), (27943, 1), (27946, 2), (27949, 1), (27953, 2), (27955, 2), (27957, 1), (27958, 1), (27959, 3), (27961, 2), (27965, 1), (27966, 1), (27967, 1), (27973, 1), (27974, 1), (27977, 2), (27982, 1), (27983, 1), (27985, 2), (27986, 2), (27987, 2), (27989, 1), (27991, 1), (27995, 2), (27997, 1), (27998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero140F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos140F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck140F

#print axioms MonskyCheck140F.sel_zero140F
#print axioms MonskyCheck140F.sel_pos140F
