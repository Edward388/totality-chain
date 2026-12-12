/-
  bsd/MonskyCheck205F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 40801 ≤ n ≤ 41000, the lists of
  bsd/MonskyCheck205, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero205F   s₂(n) = 0 for every n in zeroList
    sel_pos205F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck205F
open MonskyCheck MonskyFast

def zeroList : List Nat := [40809, 40810, 40818, 40819, 40826, 40835, 40843, 40857, 40859, 40865, 40867, 40881, 40883, 40891, 40906, 40913, 40929, 40930, 40937, 40938, 40939, 40946, 40947, 40953, 40954, 40962, 40963, 40970, 40979, 40985, 40987]
def posList : List (Nat × Nat) := [(40801, 2), (40802, 2), (40803, 2), (40805, 3), (40807, 1), (40811, 2), (40813, 1), (40814, 1), (40821, 1), (40822, 1), (40823, 1), (40827, 2), (40829, 1), (40830, 1), (40831, 1), (40834, 2), (40837, 3), (40838, 1), (40839, 1), (40841, 2), (40845, 1), (40846, 1), (40847, 1), (40849, 2), (40853, 1), (40854, 1), (40855, 1), (40858, 2), (40861, 1), (40862, 1), (40863, 1), (40870, 1), (40871, 3), (40873, 2), (40874, 2), (40877, 1), (40879, 1), (40882, 2), (40885, 3), (40886, 1), (40889, 2), (40890, 2), (40893, 1), (40894, 3), (40895, 1), (40897, 2), (40899, 2), (40901, 1), (40902, 1), (40903, 1), (40907, 2), (40909, 1), (40910, 1), (40911, 1), (40917, 1), (40918, 1), (40919, 1), (40921, 2), (40922, 2), (40926, 1), (40927, 1), (40933, 1), (40934, 1), (40935, 1), (40942, 1), (40943, 3), (40945, 2), (40949, 1), (40951, 3), (40955, 2), (40957, 1), (40958, 1), (40961, 2), (40965, 1), (40966, 1), (40967, 3), (40969, 2), (40971, 2), (40973, 1), (40974, 1), (40978, 2), (40981, 1), (40982, 1), (40983, 1), (40989, 1), (40990, 1), (40991, 1), (40993, 2), (40994, 2), (40997, 1), (40998, 1), (40999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero205F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos205F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck205F

#print axioms MonskyCheck205F.sel_zero205F
#print axioms MonskyCheck205F.sel_pos205F
