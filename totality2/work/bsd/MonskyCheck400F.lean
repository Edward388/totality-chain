/-
  bsd/MonskyCheck400F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 79801 ≤ n ≤ 80000, the lists of
  bsd/MonskyCheck400, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero400F   s₂(n) = 0 for every n in zeroList
    sel_pos400F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck400F
open MonskyCheck MonskyFast

def zeroList : List Nat := [79802, 79810, 79811, 79818, 79819, 79827, 79833, 79835, 79842, 79843, 79851, 79859, 79867, 79881, 79882, 79890, 79891, 79899, 79907, 79914, 79930, 79939, 79946, 79962, 79963, 79969, 79977, 79978, 79979, 79986, 79987, 79994, 79995]
def posList : List (Nat × Nat) := [(79801, 2), (79805, 1), (79806, 1), (79807, 1), (79809, 2), (79813, 1), (79814, 1), (79815, 1), (79817, 2), (79822, 1), (79823, 1), (79826, 2), (79829, 1), (79831, 3), (79834, 2), (79837, 1), (79838, 1), (79841, 2), (79845, 1), (79846, 1), (79847, 1), (79849, 2), (79853, 1), (79854, 1), (79855, 1), (79858, 2), (79861, 1), (79862, 3), (79863, 1), (79865, 2), (79869, 3), (79871, 1), (79873, 2), (79874, 2), (79877, 1), (79878, 1), (79883, 2), (79885, 1), (79886, 1), (79887, 1), (79889, 2), (79894, 1), (79897, 2), (79898, 2), (79901, 1), (79903, 1), (79905, 2), (79906, 2), (79909, 1), (79910, 1), (79913, 2), (79915, 2), (79917, 1), (79918, 3), (79921, 2), (79922, 4), (79923, 2), (79926, 1), (79927, 1), (79931, 2), (79933, 1), (79934, 1), (79941, 1), (79942, 1), (79943, 1), (79945, 2), (79949, 1), (79951, 1), (79953, 2), (79954, 2), (79955, 2), (79957, 1), (79958, 1), (79959, 1), (79961, 2), (79966, 1), (79967, 1), (79970, 2), (79971, 2), (79973, 1), (79982, 1), (79985, 2), (79989, 1), (79990, 1), (79991, 1), (79993, 2), (79997, 1), (79998, 1), (79999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero400F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos400F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck400F

#print axioms MonskyCheck400F.sel_zero400F
#print axioms MonskyCheck400F.sel_pos400F
