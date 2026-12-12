/-
  bsd/MonskyCheck430F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 85801 ≤ n ≤ 86000, the lists of
  bsd/MonskyCheck430, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero430F   s₂(n) = 0 for every n in zeroList
    sel_pos430F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck430F
open MonskyCheck MonskyFast

def zeroList : List Nat := [85802, 85809, 85810, 85811, 85819, 85826, 85827, 85834, 85835, 85843, 85857, 85859, 85881, 85883, 85898, 85907, 85915, 85929, 85931, 85937, 85938, 85939, 85947, 85953, 85954, 85961, 85970, 85978, 85987]
def posList : List (Nat × Nat) := [(85801, 2), (85803, 2), (85807, 1), (85813, 1), (85814, 1), (85817, 2), (85818, 2), (85821, 1), (85822, 1), (85823, 1), (85829, 1), (85830, 1), (85831, 1), (85837, 1), (85838, 1), (85839, 1), (85841, 2), (85845, 1), (85846, 1), (85847, 1), (85853, 1), (85854, 1), (85855, 1), (85858, 2), (85861, 1), (85862, 1), (85863, 1), (85865, 2), (85866, 2), (85867, 2), (85870, 1), (85871, 1), (85873, 2), (85874, 2), (85877, 1), (85879, 1), (85882, 2), (85885, 1), (85886, 1), (85889, 2), (85890, 2), (85891, 2), (85893, 1), (85894, 1), (85895, 3), (85899, 2), (85901, 1), (85902, 1), (85903, 1), (85906, 2), (85909, 1), (85911, 1), (85913, 2), (85917, 1), (85919, 3), (85921, 2), (85922, 2), (85926, 1), (85927, 1), (85930, 2), (85933, 1), (85934, 1), (85935, 1), (85942, 1), (85943, 1), (85945, 2), (85949, 1), (85951, 1), (85955, 2), (85957, 1), (85958, 1), (85962, 2), (85963, 2), (85965, 1), (85966, 1), (85967, 1), (85969, 4), (85971, 2), (85973, 3), (85974, 1), (85979, 2), (85981, 1), (85982, 1), (85983, 1), (85985, 2), (85989, 1), (85990, 1), (85991, 1), (85993, 4), (85994, 2), (85997, 1), (85998, 1), (85999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero430F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos430F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck430F

#print axioms MonskyCheck430F.sel_zero430F
#print axioms MonskyCheck430F.sel_pos430F
