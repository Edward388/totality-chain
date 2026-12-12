/-
  bsd/MonskyCheck685F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 136801 ≤ n ≤ 137000, the lists of
  bsd/MonskyCheck685, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero685F   s₂(n) = 0 for every n in zeroList
    sel_pos685F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck685F
open MonskyCheck MonskyFast

def zeroList : List Nat := [136811, 136835, 136842, 136858, 136859, 136866, 136867, 136874, 136883, 136891, 136905, 136907, 136915, 136922, 136923, 136930, 136938, 136939, 136954, 136961, 136963, 136970, 136977, 136979, 136987, 136994, 136995]
def posList : List (Nat × Nat) := [(136801, 2), (136802, 4), (136803, 2), (136805, 3), (136807, 1), (136810, 2), (136813, 1), (136814, 1), (136815, 1), (136817, 2), (136821, 1), (136822, 1), (136823, 1), (136829, 1), (136830, 3), (136831, 1), (136833, 2), (136834, 2), (136837, 3), (136838, 1), (136839, 1), (136841, 2), (136843, 2), (136846, 1), (136847, 1), (136849, 2), (136853, 1), (136855, 1), (136861, 1), (136862, 1), (136865, 2), (136869, 1), (136870, 1), (136871, 3), (136873, 2), (136877, 3), (136878, 1), (136879, 1), (136882, 4), (136885, 1), (136886, 1), (136887, 1), (136889, 2), (136893, 1), (136894, 1), (136895, 1), (136897, 2), (136898, 2), (136901, 1), (136902, 1), (136903, 1), (136909, 3), (136910, 1), (136911, 1), (136913, 2), (136914, 2), (136918, 3), (136919, 1), (136921, 2), (136927, 1), (136929, 2), (136931, 2), (136933, 1), (136934, 1), (136937, 2), (136941, 1), (136942, 1), (136943, 1), (136945, 4), (136946, 2), (136947, 2), (136949, 1), (136951, 1), (136957, 1), (136959, 1), (136965, 1), (136966, 1), (136967, 1), (136969, 2), (136973, 1), (136974, 1), (136978, 2), (136981, 1), (136982, 1), (136983, 1), (136985, 2), (136990, 1), (136991, 1), (136993, 2), (136997, 1), (136999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero685F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos685F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck685F

#print axioms MonskyCheck685F.sel_zero685F
#print axioms MonskyCheck685F.sel_pos685F
