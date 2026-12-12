/-
  bsd/MonskyCheck115F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 22801 ≤ n ≤ 23000, the lists of
  bsd/MonskyCheck115, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero115F   s₂(n) = 0 for every n in zeroList
    sel_pos115F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck115F
open MonskyCheck MonskyFast

def zeroList : List Nat := [22802, 22803, 22809, 22811, 22818, 22826, 22835, 22841, 22858, 22859, 22874, 22881, 22891, 22899, 22907, 22913, 22915, 22922, 22929, 22930, 22938, 22947, 22963, 22970, 22971, 22979, 22987]
def posList : List (Nat × Nat) := [(22805, 3), (22807, 1), (22810, 2), (22813, 1), (22814, 1), (22817, 2), (22819, 2), (22821, 1), (22822, 1), (22823, 1), (22827, 2), (22829, 3), (22830, 1), (22837, 1), (22838, 1), (22839, 1), (22843, 2), (22845, 1), (22846, 1), (22847, 1), (22849, 2), (22853, 1), (22854, 1), (22855, 1), (22857, 2), (22861, 1), (22862, 3), (22863, 1), (22865, 2), (22866, 2), (22867, 2), (22870, 1), (22871, 1), (22873, 4), (22877, 1), (22879, 3), (22882, 2), (22885, 1), (22886, 1), (22889, 2), (22890, 2), (22893, 1), (22894, 1), (22895, 1), (22897, 2), (22901, 1), (22902, 1), (22903, 1), (22906, 2), (22909, 1), (22910, 1), (22911, 1), (22917, 1), (22918, 1), (22919, 1), (22921, 2), (22926, 1), (22927, 1), (22931, 2), (22933, 1), (22934, 1), (22935, 1), (22937, 2), (22939, 2), (22942, 1), (22943, 1), (22945, 2), (22946, 2), (22949, 3), (22951, 1), (22953, 2), (22954, 2), (22955, 2), (22957, 1), (22958, 1), (22961, 2), (22962, 2), (22965, 1), (22966, 1), (22967, 1), (22969, 2), (22973, 1), (22974, 1), (22978, 2), (22982, 1), (22983, 1), (22985, 2), (22989, 3), (22991, 1), (22993, 2), (22994, 2), (22997, 3), (22998, 1), (22999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero115F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos115F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck115F

#print axioms MonskyCheck115F.sel_zero115F
#print axioms MonskyCheck115F.sel_pos115F
