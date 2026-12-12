/-
  bsd/MonskyCheck970F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 193801 ≤ n ≤ 194000, the lists of
  bsd/MonskyCheck970, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero970F   s₂(n) = 0 for every n in zeroList
    sel_pos970F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck970F
open MonskyCheck MonskyFast

def zeroList : List Nat := [193801, 193803, 193809, 193810, 193811, 193834, 193835, 193859, 193865, 193866, 193867, 193874, 193881, 193882, 193883, 193890, 193891, 193897, 193898, 193915, 193921, 193930, 193931, 193938, 193939, 193946, 193947, 193954, 193970, 193971, 193978, 193979, 193985, 193994]
def posList : List (Nat × Nat) := [(193802, 2), (193805, 1), (193807, 1), (193813, 1), (193814, 1), (193817, 2), (193818, 2), (193822, 1), (193823, 3), (193826, 2), (193827, 2), (193829, 1), (193830, 1), (193831, 1), (193837, 1), (193838, 1), (193839, 1), (193841, 2), (193845, 1), (193846, 1), (193847, 1), (193849, 2), (193853, 1), (193854, 1), (193855, 1), (193858, 2), (193861, 1), (193862, 1), (193863, 1), (193870, 1), (193871, 1), (193873, 2), (193877, 1), (193879, 1), (193885, 1), (193886, 1), (193889, 2), (193894, 1), (193895, 1), (193899, 2), (193901, 1), (193902, 1), (193903, 1), (193906, 2), (193907, 2), (193909, 1), (193910, 1), (193911, 1), (193913, 2), (193917, 1), (193918, 1), (193922, 2), (193926, 1), (193927, 1), (193929, 2), (193933, 1), (193934, 1), (193935, 1), (193937, 2), (193943, 1), (193945, 2), (193949, 1), (193951, 1), (193953, 2), (193955, 2), (193957, 1), (193958, 1), (193961, 2), (193962, 2), (193965, 1), (193966, 1), (193967, 1), (193969, 2), (193973, 1), (193974, 1), (193981, 1), (193982, 3), (193983, 1), (193987, 2), (193989, 1), (193990, 1), (193993, 2), (193997, 1), (193998, 1), (193999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero970F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos970F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck970F

#print axioms MonskyCheck970F.sel_zero970F
#print axioms MonskyCheck970F.sel_pos970F
