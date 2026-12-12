/-
  bsd/MonskyCheck65F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 12801 ≤ n ≤ 13000, the lists of
  bsd/MonskyCheck65, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero65F   s₂(n) = 0 for every n in zeroList
    sel_pos65F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck65F
open MonskyCheck MonskyFast

def zeroList : List Nat := [12801, 12802, 12810, 12811, 12818, 12827, 12842, 12849, 12851, 12858, 12867, 12874, 12881, 12899, 12907, 12914, 12921, 12923, 12938, 12939, 12945, 12954, 12963, 12970, 12971, 12977, 12979, 12993, 12995]
def posList : List (Nat × Nat) := [(12803, 2), (12805, 1), (12806, 1), (12809, 2), (12813, 1), (12814, 1), (12815, 1), (12817, 2), (12819, 2), (12821, 1), (12822, 3), (12823, 1), (12829, 1), (12830, 1), (12831, 1), (12833, 2), (12835, 2), (12837, 1), (12839, 1), (12841, 2), (12845, 1), (12846, 1), (12847, 1), (12853, 1), (12854, 1), (12855, 1), (12857, 2), (12859, 2), (12862, 1), (12863, 1), (12865, 2), (12866, 2), (12869, 3), (12871, 1), (12873, 2), (12877, 1), (12878, 1), (12882, 2), (12883, 2), (12885, 1), (12886, 1), (12889, 2), (12890, 2), (12891, 2), (12893, 1), (12894, 1), (12895, 1), (12898, 2), (12901, 1), (12902, 1), (12903, 1), (12905, 2), (12909, 1), (12910, 1), (12911, 1), (12913, 2), (12917, 1), (12918, 1), (12919, 1), (12922, 2), (12926, 1), (12927, 1), (12929, 2), (12930, 2), (12931, 2), (12934, 1), (12935, 3), (12937, 4), (12941, 1), (12946, 2), (12949, 1), (12953, 2), (12955, 2), (12957, 1), (12958, 1), (12959, 1), (12961, 2), (12962, 2), (12965, 1), (12966, 3), (12967, 1), (12973, 1), (12974, 1), (12981, 1), (12982, 1), (12983, 1), (12986, 2), (12989, 1), (12990, 1), (12991, 1), (12994, 4), (12997, 1), (12998, 1), (12999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero65F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos65F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck65F

#print axioms MonskyCheck65F.sel_zero65F
#print axioms MonskyCheck65F.sel_pos65F
