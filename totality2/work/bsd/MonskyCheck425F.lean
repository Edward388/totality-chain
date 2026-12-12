/-
  bsd/MonskyCheck425F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 84801 ≤ n ≤ 85000, the lists of
  bsd/MonskyCheck425, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero425F   s₂(n) = 0 for every n in zeroList
    sel_pos425F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck425F
open MonskyCheck MonskyFast

def zeroList : List Nat := [84801, 84802, 84803, 84810, 84811, 84826, 84827, 84849, 84858, 84859, 84865, 84867, 84874, 84883, 84889, 84899, 84921, 84922, 84923, 84929, 84938, 84945, 84947, 84953, 84955, 84971, 84979, 84985]
def posList : List (Nat × Nat) := [(84805, 1), (84806, 1), (84809, 2), (84813, 1), (84814, 1), (84815, 1), (84817, 2), (84818, 2), (84822, 1), (84823, 1), (84829, 1), (84830, 1), (84831, 1), (84833, 2), (84837, 1), (84839, 1), (84841, 2), (84842, 2), (84845, 3), (84846, 1), (84847, 1), (84851, 2), (84853, 3), (84854, 1), (84855, 1), (84857, 2), (84862, 1), (84863, 1), (84866, 2), (84869, 1), (84871, 1), (84873, 2), (84877, 3), (84881, 2), (84882, 2), (84885, 1), (84886, 1), (84887, 1), (84890, 2), (84891, 2), (84893, 1), (84894, 1), (84895, 1), (84898, 2), (84901, 1), (84902, 1), (84903, 1), (84905, 2), (84907, 2), (84909, 1), (84910, 1), (84911, 1), (84913, 2), (84914, 2), (84918, 1), (84919, 1), (84926, 1), (84927, 1), (84930, 2), (84931, 2), (84934, 1), (84935, 1), (84937, 2), (84939, 2), (84943, 1), (84946, 2), (84949, 3), (84954, 2), (84957, 1), (84958, 1), (84959, 1), (84961, 2), (84962, 2), (84963, 2), (84965, 1), (84967, 1), (84970, 2), (84973, 1), (84974, 1), (84977, 2), (84981, 1), (84982, 1), (84983, 3), (84986, 2), (84989, 3), (84990, 1), (84991, 1), (84993, 2), (84994, 2), (84995, 2), (84997, 1), (84998, 1), (84999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero425F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos425F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck425F

#print axioms MonskyCheck425F.sel_zero425F
#print axioms MonskyCheck425F.sel_pos425F
