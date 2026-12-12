/-
  bsd/MonskyCheck155F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 30801 ≤ n ≤ 31000, the lists of
  bsd/MonskyCheck155, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero155F   s₂(n) = 0 for every n in zeroList
    sel_pos155F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck155F
open MonskyCheck MonskyFast

def zeroList : List Nat := [30801, 30803, 30811, 30818, 30826, 30827, 30833, 30835, 30842, 30849, 30851, 30857, 30858, 30859, 30867, 30873, 30874, 30882, 30905, 30913, 30921, 30922, 30931, 30938, 30939, 30945, 30954, 30971, 30986, 30993]
def posList : List (Nat × Nat) := [(30802, 2), (30805, 3), (30806, 3), (30809, 2), (30810, 2), (30813, 1), (30814, 3), (30815, 1), (30817, 2), (30819, 2), (30822, 1), (30823, 1), (30829, 1), (30830, 1), (30831, 1), (30837, 1), (30838, 1), (30839, 1), (30841, 2), (30845, 3), (30846, 3), (30847, 1), (30853, 1), (30854, 1), (30862, 1), (30863, 1), (30865, 2), (30866, 2), (30869, 1), (30871, 1), (30877, 3), (30878, 1), (30881, 2), (30883, 2), (30885, 1), (30886, 1), (30887, 1), (30889, 2), (30890, 2), (30891, 2), (30893, 1), (30894, 1), (30895, 1), (30898, 2), (30901, 1), (30902, 1), (30903, 1), (30907, 2), (30909, 1), (30910, 1), (30911, 1), (30914, 2), (30917, 1), (30918, 1), (30929, 2), (30930, 2), (30934, 1), (30935, 1), (30937, 2), (30941, 1), (30943, 1), (30946, 2), (30947, 2), (30949, 1), (30953, 2), (30955, 2), (30957, 1), (30958, 3), (30959, 1), (30961, 2), (30962, 2), (30963, 2), (30965, 1), (30966, 1), (30967, 1), (30970, 2), (30973, 1), (30974, 1), (30977, 2), (30979, 2), (30981, 1), (30982, 1), (30983, 1), (30985, 2), (30989, 3), (30990, 1), (30991, 3), (30994, 2), (30995, 2), (30997, 1), (30998, 3), (30999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero155F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos155F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck155F

#print axioms MonskyCheck155F.sel_zero155F
#print axioms MonskyCheck155F.sel_pos155F
