/-
  bsd/MonskyCheck495F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 98801 ≤ n ≤ 99000, the lists of
  bsd/MonskyCheck495, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero495F   s₂(n) = 0 for every n in zeroList
    sel_pos495F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck495F
open MonskyCheck MonskyFast

def zeroList : List Nat := [98803, 98817, 98819, 98841, 98842, 98858, 98867, 98889, 98891, 98899, 98907, 98913, 98915, 98930, 98939, 98945, 98947, 98954, 98961, 98963, 98971, 98979, 98995]
def posList : List (Nat × Nat) := [(98801, 2), (98805, 1), (98806, 1), (98807, 1), (98809, 2), (98810, 4), (98813, 1), (98814, 1), (98815, 1), (98818, 2), (98821, 3), (98822, 1), (98823, 1), (98826, 2), (98827, 2), (98830, 1), (98831, 1), (98834, 2), (98835, 2), (98837, 1), (98839, 1), (98843, 2), (98845, 1), (98846, 1), (98849, 2), (98851, 2), (98853, 1), (98854, 1), (98855, 1), (98859, 2), (98861, 3), (98862, 1), (98863, 1), (98866, 2), (98869, 1), (98870, 1), (98871, 1), (98873, 2), (98877, 1), (98878, 1), (98879, 1), (98881, 2), (98885, 1), (98886, 1), (98887, 1), (98890, 2), (98893, 1), (98894, 1), (98895, 1), (98897, 2), (98898, 2), (98902, 1), (98903, 1), (98905, 2), (98906, 2), (98909, 1), (98911, 1), (98917, 1), (98918, 1), (98921, 2), (98922, 2), (98926, 1), (98927, 1), (98929, 2), (98933, 1), (98934, 1), (98935, 1), (98938, 2), (98941, 1), (98942, 1), (98943, 1), (98949, 1), (98951, 1), (98953, 2), (98957, 1), (98958, 1), (98959, 1), (98962, 2), (98965, 1), (98966, 1), (98967, 1), (98969, 2), (98970, 2), (98974, 1), (98977, 2), (98981, 1), (98985, 2), (98986, 2), (98987, 2), (98989, 1), (98990, 1), (98993, 2), (98994, 2), (98997, 1), (98998, 1), (98999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero495F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos495F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck495F

#print axioms MonskyCheck495F.sel_zero495F
#print axioms MonskyCheck495F.sel_pos495F
