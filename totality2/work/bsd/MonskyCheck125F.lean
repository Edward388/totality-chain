/-
  bsd/MonskyCheck125F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 24801 ≤ n ≤ 25000, the lists of
  bsd/MonskyCheck125, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero125F   s₂(n) = 0 for every n in zeroList
    sel_pos125F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck125F
open MonskyCheck MonskyFast

def zeroList : List Nat := [24801, 24803, 24810, 24811, 24819, 24826, 24827, 24833, 24834, 24835, 24842, 24851, 24859, 24873, 24874, 24881, 24883, 24890, 24891, 24898, 24906, 24907, 24915, 24923, 24937, 24945, 24954, 24955, 24963, 24969, 24970, 24971, 24978, 24979, 24985]
def posList : List (Nat × Nat) := [(24802, 2), (24806, 1), (24807, 1), (24809, 2), (24814, 1), (24815, 1), (24817, 2), (24818, 2), (24821, 1), (24823, 1), (24829, 1), (24830, 1), (24837, 1), (24838, 1), (24839, 1), (24841, 2), (24845, 3), (24846, 1), (24847, 1), (24853, 3), (24855, 1), (24857, 2), (24861, 1), (24862, 1), (24865, 2), (24866, 2), (24869, 1), (24870, 1), (24871, 1), (24877, 1), (24878, 1), (24879, 1), (24882, 2), (24886, 1), (24887, 3), (24889, 2), (24893, 1), (24895, 1), (24897, 2), (24899, 2), (24901, 3), (24902, 1), (24905, 2), (24910, 1), (24911, 1), (24913, 2), (24914, 2), (24917, 1), (24918, 3), (24919, 1), (24922, 2), (24927, 1), (24929, 2), (24931, 2), (24933, 1), (24934, 1), (24935, 1), (24938, 2), (24942, 1), (24943, 1), (24946, 2), (24947, 2), (24949, 1), (24951, 1), (24953, 2), (24958, 1), (24959, 1), (24961, 2), (24962, 2), (24965, 1), (24967, 1), (24973, 3), (24974, 1), (24977, 2), (24981, 1), (24982, 1), (24983, 1), (24987, 2), (24989, 1), (24991, 1), (24994, 2), (24995, 2), (24997, 1), (24998, 1), (24999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero125F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos125F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck125F

#print axioms MonskyCheck125F.sel_zero125F
#print axioms MonskyCheck125F.sel_pos125F
