/-
  bsd/MonskyCheck360F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 71801 ≤ n ≤ 72000, the lists of
  bsd/MonskyCheck360, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero360F   s₂(n) = 0 for every n in zeroList
    sel_pos360F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck360F
open MonskyCheck MonskyFast

def zeroList : List Nat := [71801, 71803, 71817, 71818, 71819, 71826, 71827, 71841, 71843, 71851, 71858, 71859, 71866, 71867, 71882, 71889, 71898, 71899, 71906, 71907, 71913, 71921, 71922, 71930, 71947, 71962, 71963, 71971, 71978, 71979, 71987]
def posList : List (Nat × Nat) := [(71805, 1), (71806, 1), (71807, 1), (71809, 2), (71810, 2), (71813, 1), (71814, 1), (71815, 3), (71821, 1), (71822, 1), (71823, 1), (71830, 1), (71831, 1), (71833, 2), (71835, 2), (71837, 1), (71842, 2), (71845, 3), (71846, 1), (71849, 2), (71853, 1), (71854, 1), (71855, 1), (71857, 2), (71861, 1), (71862, 1), (71863, 1), (71869, 1), (71870, 1), (71871, 1), (71873, 4), (71877, 1), (71878, 1), (71879, 1), (71881, 2), (71885, 1), (71886, 1), (71887, 1), (71890, 2), (71891, 2), (71893, 3), (71894, 1), (71895, 1), (71897, 2), (71902, 1), (71903, 1), (71905, 2), (71909, 1), (71911, 3), (71914, 2), (71915, 2), (71917, 1), (71918, 1), (71923, 2), (71926, 1), (71927, 3), (71929, 2), (71931, 2), (71933, 1), (71934, 1), (71935, 1), (71938, 2), (71939, 2), (71941, 1), (71942, 1), (71943, 1), (71945, 2), (71949, 1), (71951, 1), (71953, 2), (71954, 2), (71957, 1), (71958, 1), (71959, 1), (71965, 1), (71966, 1), (71967, 1), (71969, 2), (71970, 2), (71974, 1), (71977, 2), (71983, 1), (71985, 2), (71986, 2), (71989, 1), (71990, 1), (71993, 2), (71997, 1), (71998, 1), (71999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero360F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos360F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck360F

#print axioms MonskyCheck360F.sel_zero360F
#print axioms MonskyCheck360F.sel_pos360F
