/-
  bsd/MonskyCheck330F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 65801 ≤ n ≤ 66000, the lists of
  bsd/MonskyCheck330, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero330F   s₂(n) = 0 for every n in zeroList
    sel_pos330F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck330F
open MonskyCheck MonskyFast

def zeroList : List Nat := [65802, 65810, 65818, 65827, 65833, 65834, 65841, 65843, 65851, 65857, 65859, 65866, 65867, 65873, 65874, 65882, 65890, 65891, 65899, 65913, 65914, 65915, 65922, 65923, 65931, 65937, 65946, 65947, 65955, 65963, 65987, 65995]
def posList : List (Nat × Nat) := [(65801, 2), (65803, 2), (65805, 1), (65806, 1), (65809, 2), (65811, 2), (65813, 1), (65814, 1), (65815, 1), (65819, 2), (65821, 1), (65822, 1), (65823, 1), (65829, 1), (65830, 1), (65831, 1), (65837, 1), (65838, 1), (65839, 1), (65842, 2), (65845, 1), (65846, 1), (65847, 1), (65849, 2), (65854, 1), (65855, 1), (65858, 2), (65861, 1), (65865, 2), (65869, 1), (65870, 1), (65877, 1), (65878, 1), (65879, 3), (65881, 2), (65883, 2), (65885, 1), (65886, 1), (65887, 3), (65893, 1), (65894, 1), (65895, 1), (65897, 2), (65901, 1), (65902, 1), (65903, 1), (65906, 2), (65909, 3), (65911, 1), (65917, 1), (65918, 1), (65919, 1), (65921, 2), (65926, 1), (65927, 1), (65929, 2), (65930, 2), (65933, 1), (65935, 1), (65938, 2), (65939, 2), (65941, 1), (65942, 1), (65949, 1), (65951, 1), (65953, 2), (65957, 1), (65958, 3), (65959, 3), (65962, 2), (65965, 1), (65966, 1), (65967, 1), (65969, 4), (65971, 2), (65973, 1), (65974, 1), (65977, 2), (65978, 2), (65981, 1), (65982, 1), (65983, 1), (65985, 2), (65986, 2), (65989, 1), (65990, 1), (65991, 1), (65993, 2), (65994, 2), (65998, 1), (65999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero330F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos330F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck330F

#print axioms MonskyCheck330F.sel_zero330F
#print axioms MonskyCheck330F.sel_pos330F
