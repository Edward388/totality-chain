/-
  bsd/MonskyCheck380F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 75801 ≤ n ≤ 76000, the lists of
  bsd/MonskyCheck380, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero380F   s₂(n) = 0 for every n in zeroList
    sel_pos380F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck380F
open MonskyCheck MonskyFast

def zeroList : List Nat := [75801, 75811, 75818, 75842, 75851, 75874, 75883, 75889, 75890, 75891, 75898, 75905, 75907, 75914, 75921, 75931, 75938, 75939, 75947, 75954, 75962, 75971, 75977, 75979, 75994]
def posList : List (Nat × Nat) := [(75802, 2), (75805, 3), (75806, 1), (75813, 1), (75814, 1), (75815, 1), (75817, 2), (75819, 2), (75821, 1), (75822, 1), (75823, 3), (75826, 2), (75827, 2), (75829, 1), (75830, 1), (75831, 1), (75833, 2), (75835, 2), (75837, 1), (75838, 1), (75839, 1), (75841, 2), (75845, 1), (75846, 1), (75847, 1), (75849, 2), (75853, 1), (75854, 1), (75855, 1), (75857, 2), (75858, 2), (75859, 2), (75862, 1), (75863, 1), (75865, 2), (75866, 2), (75869, 1), (75871, 3), (75873, 2), (75877, 1), (75878, 1), (75882, 2), (75885, 1), (75886, 1), (75887, 1), (75893, 3), (75894, 1), (75895, 1), (75899, 2), (75902, 1), (75903, 1), (75909, 1), (75910, 1), (75911, 1), (75913, 2), (75917, 1), (75918, 1), (75922, 2), (75923, 2), (75926, 1), (75927, 1), (75929, 2), (75930, 2), (75934, 1), (75935, 1), (75937, 2), (75941, 1), (75943, 1), (75945, 2), (75946, 2), (75949, 1), (75953, 2), (75955, 2), (75957, 1), (75958, 1), (75959, 1), (75961, 2), (75963, 2), (75965, 1), (75966, 1), (75967, 1), (75970, 2), (75973, 1), (75974, 1), (75981, 1), (75982, 1), (75983, 1), (75985, 2), (75986, 2), (75989, 1), (75990, 1), (75991, 1), (75993, 2), (75995, 2), (75997, 1), (75998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero380F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos380F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck380F

#print axioms MonskyCheck380F.sel_zero380F
#print axioms MonskyCheck380F.sel_pos380F
