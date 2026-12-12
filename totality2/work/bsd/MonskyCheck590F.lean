/-
  bsd/MonskyCheck590F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 117801 ≤ n ≤ 118000, the lists of
  bsd/MonskyCheck590, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero590F   s₂(n) = 0 for every n in zeroList
    sel_pos590F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck590F
open MonskyCheck MonskyFast

def zeroList : List Nat := [117802, 117811, 117818, 117834, 117835, 117849, 117851, 117857, 117865, 117866, 117867, 117883, 117890, 117897, 117898, 117899, 117906, 117907, 117915, 117921, 117923, 117930, 117931, 117938, 117947, 117953, 117961, 117969, 117970, 117979, 117985, 117986, 117987, 117994]
def posList : List (Nat × Nat) := [(117803, 2), (117805, 3), (117806, 1), (117807, 1), (117809, 2), (117813, 1), (117814, 1), (117815, 1), (117817, 2), (117821, 1), (117822, 3), (117823, 1), (117826, 2), (117827, 2), (117829, 1), (117830, 1), (117831, 1), (117833, 2), (117838, 1), (117839, 1), (117841, 2), (117842, 2), (117843, 2), (117847, 1), (117853, 1), (117858, 2), (117859, 4), (117861, 1), (117862, 1), (117863, 1), (117869, 1), (117870, 1), (117871, 1), (117874, 2), (117877, 1), (117878, 3), (117879, 1), (117881, 2), (117885, 1), (117886, 1), (117887, 1), (117889, 2), (117893, 1), (117895, 1), (117901, 1), (117902, 3), (117903, 1), (117905, 2), (117910, 1), (117911, 1), (117913, 2), (117914, 2), (117917, 1), (117919, 1), (117922, 2), (117926, 1), (117929, 2), (117933, 1), (117934, 1), (117935, 1), (117937, 2), (117939, 2), (117941, 1), (117942, 1), (117946, 2), (117949, 1), (117951, 1), (117955, 2), (117957, 1), (117958, 1), (117959, 1), (117965, 1), (117966, 1), (117971, 2), (117973, 1), (117974, 1), (117977, 2), (117982, 1), (117983, 1), (117989, 1), (117991, 1), (117993, 2), (117995, 2), (117997, 1), (117998, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero590F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos590F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck590F

#print axioms MonskyCheck590F.sel_zero590F
#print axioms MonskyCheck590F.sel_pos590F
