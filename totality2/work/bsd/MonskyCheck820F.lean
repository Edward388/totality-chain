/-
  bsd/MonskyCheck820F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 163801 ≤ n ≤ 164000, the lists of
  bsd/MonskyCheck820, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero820F   s₂(n) = 0 for every n in zeroList
    sel_pos820F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck820F
open MonskyCheck MonskyFast

def zeroList : List Nat := [163801, 163802, 163810, 163811, 163817, 163819, 163826, 163833, 163835, 163851, 163857, 163859, 163866, 163873, 163882, 163883, 163889, 163891, 163898, 163913, 163915, 163922, 163938, 163946, 163961, 163970, 163977, 163978, 163979, 163987]
def posList : List (Nat × Nat) := [(163803, 2), (163806, 1), (163813, 3), (163814, 1), (163815, 1), (163821, 1), (163822, 1), (163823, 1), (163829, 1), (163830, 1), (163831, 1), (163837, 1), (163838, 1), (163839, 1), (163841, 2), (163842, 2), (163843, 2), (163846, 1), (163847, 1), (163849, 2), (163853, 1), (163855, 1), (163858, 2), (163861, 1), (163862, 1), (163865, 4), (163867, 2), (163869, 1), (163870, 1), (163871, 1), (163874, 2), (163877, 1), (163878, 1), (163879, 1), (163885, 1), (163886, 1), (163887, 1), (163893, 1), (163895, 1), (163897, 2), (163901, 1), (163902, 1), (163903, 1), (163906, 2), (163907, 2), (163909, 1), (163910, 1), (163911, 1), (163914, 2), (163918, 3), (163919, 3), (163921, 2), (163923, 2), (163927, 1), (163929, 2), (163931, 2), (163933, 1), (163934, 1), (163937, 2), (163939, 2), (163941, 1), (163942, 1), (163943, 1), (163945, 2), (163947, 2), (163949, 1), (163951, 1), (163957, 1), (163958, 1), (163959, 1), (163963, 2), (163965, 1), (163966, 3), (163967, 1), (163969, 2), (163973, 1), (163974, 1), (163981, 1), (163982, 1), (163983, 1), (163985, 2), (163986, 2), (163991, 1), (163993, 2), (163994, 2), (163997, 1), (163999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero820F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos820F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck820F

#print axioms MonskyCheck820F.sel_zero820F
#print axioms MonskyCheck820F.sel_pos820F
