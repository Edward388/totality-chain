/-
  bsd/MonskyCheck540F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 107801 ≤ n ≤ 108000, the lists of
  bsd/MonskyCheck540, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero540F   s₂(n) = 0 for every n in zeroList
    sel_pos540F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck540F
open MonskyCheck MonskyFast

def zeroList : List Nat := [107801, 107810, 107817, 107818, 107819, 107826, 107827, 107833, 107834, 107841, 107843, 107867, 107889, 107890, 107891, 107905, 107906, 107907, 107913, 107915, 107921, 107922, 107923, 107930, 107938, 107963, 107971, 107977, 107978, 107979, 107985, 107994]
def posList : List (Nat × Nat) := [(107803, 2), (107805, 1), (107806, 1), (107807, 3), (107809, 2), (107813, 1), (107814, 1), (107815, 1), (107821, 1), (107823, 1), (107830, 1), (107831, 3), (107835, 2), (107837, 1), (107839, 1), (107842, 2), (107845, 3), (107846, 1), (107851, 2), (107853, 1), (107854, 1), (107855, 1), (107857, 2), (107858, 2), (107859, 2), (107861, 3), (107862, 3), (107863, 1), (107866, 2), (107869, 1), (107870, 1), (107871, 1), (107873, 2), (107877, 1), (107878, 1), (107879, 1), (107881, 2), (107882, 2), (107885, 1), (107886, 1), (107887, 1), (107893, 1), (107894, 3), (107895, 1), (107897, 2), (107899, 2), (107902, 1), (107903, 1), (107914, 2), (107917, 1), (107918, 1), (107926, 1), (107927, 1), (107929, 2), (107931, 2), (107933, 1), (107934, 1), (107935, 1), (107941, 1), (107942, 1), (107943, 1), (107945, 2), (107949, 1), (107951, 1), (107953, 4), (107954, 2), (107957, 1), (107958, 3), (107959, 1), (107961, 2), (107962, 2), (107965, 1), (107966, 1), (107967, 1), (107969, 2), (107970, 2), (107974, 1), (107981, 1), (107983, 1), (107986, 2), (107987, 2), (107989, 1), (107990, 1), (107993, 2), (107995, 2), (107997, 1), (107998, 1), (107999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero540F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos540F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck540F

#print axioms MonskyCheck540F.sel_zero540F
#print axioms MonskyCheck540F.sel_pos540F
