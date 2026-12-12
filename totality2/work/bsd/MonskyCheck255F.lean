/-
  bsd/MonskyCheck255F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 50801 ≤ n ≤ 51000, the lists of
  bsd/MonskyCheck255, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero255F   s₂(n) = 0 for every n in zeroList
    sel_pos255F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck255F
open MonskyCheck MonskyFast

def zeroList : List Nat := [50802, 50803, 50811, 50819, 50826, 50835, 50842, 50843, 50866, 50867, 50883, 50889, 50891, 50897, 50899, 50906, 50923, 50937, 50938, 50945, 50946, 50947, 50961, 50962, 50970, 50971, 50977, 50986]
def posList : List (Nat × Nat) := [(50801, 2), (50806, 1), (50809, 2), (50810, 2), (50815, 1), (50817, 2), (50818, 2), (50821, 1), (50822, 1), (50827, 2), (50829, 1), (50830, 1), (50831, 1), (50833, 2), (50834, 2), (50837, 3), (50838, 1), (50839, 1), (50845, 3), (50846, 1), (50847, 1), (50849, 2), (50851, 2), (50853, 1), (50854, 1), (50855, 1), (50857, 2), (50858, 2), (50861, 3), (50863, 1), (50865, 2), (50870, 1), (50871, 1), (50873, 2), (50874, 2), (50878, 1), (50879, 1), (50881, 2), (50882, 2), (50885, 1), (50887, 1), (50890, 2), (50893, 1), (50894, 1), (50898, 2), (50902, 1), (50903, 1), (50905, 2), (50907, 2), (50909, 1), (50910, 1), (50914, 2), (50915, 2), (50917, 1), (50918, 1), (50919, 1), (50921, 2), (50926, 1), (50927, 1), (50929, 2), (50930, 2), (50934, 1), (50935, 1), (50939, 2), (50942, 1), (50943, 1), (50951, 1), (50953, 2), (50954, 2), (50955, 2), (50957, 1), (50959, 1), (50963, 2), (50965, 1), (50966, 1), (50969, 2), (50973, 1), (50974, 1), (50978, 2), (50979, 2), (50981, 1), (50982, 1), (50983, 1), (50987, 2), (50989, 1), (50990, 1), (50991, 1), (50993, 2), (50995, 2), (50997, 1), (50998, 1), (50999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero255F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos255F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck255F

#print axioms MonskyCheck255F.sel_zero255F
#print axioms MonskyCheck255F.sel_pos255F
