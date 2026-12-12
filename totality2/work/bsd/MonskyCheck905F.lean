/-
  bsd/MonskyCheck905F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 180801 ≤ n ≤ 181000, the lists of
  bsd/MonskyCheck905, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero905F   s₂(n) = 0 for every n in zeroList
    sel_pos905F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck905F
open MonskyCheck MonskyFast

def zeroList : List Nat := [180811, 180817, 180818, 180826, 180833, 180834, 180835, 180842, 180849, 180857, 180858, 180874, 180883, 180899, 180906, 180907, 180915, 180921, 180931, 180937, 180938, 180939, 180947, 180953, 180961, 180970, 180985, 180986, 180993, 180994, 180995]
def posList : List (Nat × Nat) := [(180802, 2), (180803, 2), (180805, 3), (180806, 1), (180807, 1), (180809, 2), (180813, 1), (180814, 1), (180821, 1), (180822, 1), (180823, 1), (180827, 2), (180829, 1), (180831, 1), (180838, 1), (180839, 1), (180841, 4), (180843, 2), (180845, 1), (180847, 1), (180851, 2), (180853, 1), (180854, 1), (180862, 1), (180863, 1), (180865, 2), (180866, 2), (180867, 2), (180869, 3), (180870, 1), (180871, 1), (180877, 1), (180878, 1), (180879, 1), (180881, 2), (180885, 1), (180886, 1), (180887, 3), (180889, 2), (180890, 2), (180893, 1), (180894, 1), (180897, 2), (180898, 2), (180901, 1), (180902, 1), (180903, 1), (180905, 2), (180910, 1), (180911, 1), (180913, 2), (180917, 1), (180919, 1), (180922, 2), (180923, 2), (180926, 1), (180929, 2), (180930, 2), (180933, 1), (180934, 1), (180935, 1), (180941, 1), (180942, 1), (180943, 1), (180946, 2), (180949, 1), (180951, 1), (180955, 2), (180958, 1), (180959, 1), (180962, 2), (180965, 3), (180966, 1), (180967, 3), (180969, 2), (180971, 2), (180973, 1), (180974, 1), (180977, 4), (180978, 2), (180979, 2), (180982, 3), (180983, 1), (180987, 2), (180991, 1), (180997, 1), (180998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero905F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos905F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck905F

#print axioms MonskyCheck905F.sel_zero905F
#print axioms MonskyCheck905F.sel_pos905F
