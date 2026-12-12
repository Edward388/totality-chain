/-
  bsd/MonskyCheck55F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 10801 ≤ n ≤ 11000, the lists of
  bsd/MonskyCheck55, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero55F   s₂(n) = 0 for every n in zeroList
    sel_pos55F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck55F
open MonskyCheck MonskyFast

def zeroList : List Nat := [10802, 10811, 10826, 10833, 10835, 10842, 10849, 10851, 10857, 10858, 10859, 10866, 10867, 10873, 10874, 10883, 10891, 10905, 10906, 10907, 10915, 10921, 10922, 10923, 10929, 10930, 10931, 10939, 10946, 10947, 10954, 10955, 10970, 10977, 10978, 10979, 10986, 10987, 10995]
def posList : List (Nat × Nat) := [(10801, 2), (10803, 2), (10805, 3), (10806, 3), (10807, 1), (10810, 2), (10813, 1), (10814, 1), (10815, 1), (10817, 2), (10819, 2), (10821, 1), (10822, 1), (10823, 1), (10831, 1), (10834, 2), (10837, 1), (10838, 1), (10839, 1), (10841, 2), (10843, 2), (10846, 1), (10847, 1), (10853, 1), (10855, 1), (10861, 1), (10862, 1), (10865, 2), (10869, 1), (10870, 1), (10871, 1), (10877, 3), (10879, 1), (10882, 2), (10885, 1), (10886, 1), (10887, 1), (10889, 2), (10893, 1), (10894, 1), (10895, 1), (10897, 2), (10898, 2), (10901, 1), (10902, 1), (10903, 1), (10909, 1), (10910, 1), (10911, 1), (10913, 2), (10914, 2), (10918, 1), (10919, 1), (10934, 1), (10937, 2), (10938, 2), (10941, 1), (10942, 1), (10943, 1), (10945, 2), (10949, 1), (10951, 1), (10957, 1), (10958, 1), (10959, 1), (10961, 4), (10963, 2), (10965, 1), (10966, 1), (10967, 1), (10969, 2), (10973, 1), (10974, 1), (10981, 1), (10983, 1), (10990, 1), (10991, 1), (10993, 2), (10994, 2), (10997, 1), (10999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero55F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos55F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck55F

#print axioms MonskyCheck55F.sel_zero55F
#print axioms MonskyCheck55F.sel_pos55F
