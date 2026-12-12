/-
  bsd/MonskyCheck320F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 63801 ≤ n ≤ 64000, the lists of
  bsd/MonskyCheck320, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero320F   s₂(n) = 0 for every n in zeroList
    sel_pos320F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck320F
open MonskyCheck MonskyFast

def zeroList : List Nat := [63803, 63818, 63827, 63833, 63834, 63835, 63849, 63874, 63890, 63906, 63907, 63914, 63923, 63930, 63931, 63946, 63947, 63962, 63969, 63970, 63971, 63978, 63986, 63987]
def posList : List (Nat × Nat) := [(63802, 2), (63805, 1), (63806, 1), (63807, 1), (63809, 2), (63811, 2), (63813, 1), (63814, 1), (63815, 1), (63817, 2), (63821, 1), (63822, 1), (63823, 1), (63826, 2), (63829, 1), (63830, 1), (63831, 1), (63838, 1), (63839, 1), (63841, 2), (63842, 2), (63843, 2), (63851, 2), (63853, 1), (63854, 3), (63857, 2), (63858, 2), (63859, 2), (63861, 1), (63862, 1), (63863, 1), (63865, 4), (63866, 2), (63867, 2), (63870, 1), (63871, 1), (63877, 1), (63879, 1), (63881, 2), (63883, 2), (63885, 1), (63886, 3), (63887, 1), (63889, 2), (63893, 3), (63894, 1), (63895, 1), (63898, 2), (63899, 2), (63901, 1), (63902, 1), (63903, 1), (63905, 2), (63910, 1), (63911, 3), (63913, 2), (63915, 2), (63917, 1), (63919, 3), (63921, 2), (63922, 2), (63926, 1), (63929, 2), (63933, 1), (63934, 1), (63935, 1), (63937, 4), (63938, 2), (63939, 2), (63941, 1), (63942, 3), (63943, 1), (63949, 1), (63951, 1), (63953, 2), (63955, 2), (63957, 1), (63958, 3), (63959, 3), (63961, 2), (63965, 1), (63966, 1), (63967, 1), (63973, 1), (63974, 1), (63977, 2), (63979, 2), (63982, 1), (63983, 1), (63985, 2), (63989, 3), (63991, 1), (63993, 2), (63995, 2), (63997, 1), (63998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero320F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos320F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck320F

#print axioms MonskyCheck320F.sel_zero320F
#print axioms MonskyCheck320F.sel_pos320F
