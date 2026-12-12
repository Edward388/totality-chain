/-
  bsd/MonskyCheck775F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 154801 ≤ n ≤ 155000, the lists of
  bsd/MonskyCheck775, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero775F   s₂(n) = 0 for every n in zeroList
    sel_pos775F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck775F
open MonskyCheck MonskyFast

def zeroList : List Nat := [154801, 154802, 154803, 154810, 154819, 154826, 154833, 154842, 154851, 154859, 154865, 154866, 154883, 154905, 154906, 154907, 154913, 154914, 154915, 154922, 154923, 154930, 154931, 154939, 154945, 154946, 154947, 154954, 154955, 154961, 154970, 154977, 154979, 154985, 154995]
def posList : List (Nat × Nat) := [(154805, 1), (154806, 3), (154807, 1), (154811, 2), (154813, 1), (154814, 1), (154815, 3), (154817, 2), (154821, 1), (154822, 1), (154823, 1), (154829, 1), (154830, 1), (154831, 1), (154834, 2), (154835, 2), (154837, 1), (154838, 1), (154839, 1), (154841, 2), (154843, 2), (154846, 1), (154847, 1), (154849, 2), (154853, 1), (154855, 1), (154857, 2), (154858, 2), (154861, 1), (154862, 1), (154867, 2), (154870, 1), (154871, 1), (154873, 2), (154874, 2), (154877, 1), (154878, 1), (154879, 1), (154882, 2), (154885, 1), (154886, 3), (154887, 1), (154891, 2), (154893, 1), (154894, 1), (154895, 1), (154897, 2), (154898, 2), (154901, 1), (154902, 1), (154903, 3), (154909, 1), (154910, 1), (154911, 1), (154918, 1), (154919, 1), (154921, 4), (154927, 1), (154929, 2), (154933, 1), (154934, 1), (154937, 2), (154941, 1), (154942, 1), (154943, 1), (154949, 3), (154951, 1), (154957, 1), (154958, 1), (154959, 1), (154963, 2), (154965, 1), (154966, 1), (154967, 3), (154969, 2), (154974, 1), (154978, 2), (154981, 1), (154982, 1), (154983, 1), (154986, 2), (154990, 3), (154991, 1), (154993, 2), (154994, 2), (154999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero775F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos775F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck775F

#print axioms MonskyCheck775F.sel_zero775F
#print axioms MonskyCheck775F.sel_pos775F
