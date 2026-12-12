/-
  bsd/MonskyCheck295F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 58801 ≤ n ≤ 59000, the lists of
  bsd/MonskyCheck295, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero295F   s₂(n) = 0 for every n in zeroList
    sel_pos295F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck295F
open MonskyCheck MonskyFast

def zeroList : List Nat := [58803, 58809, 58817, 58818, 58819, 58826, 58858, 58866, 58874, 58882, 58883, 58890, 58891, 58899, 58906, 58907, 58915, 58938, 58953, 58955, 58962, 58963, 58970, 58971, 58978, 58979, 58985, 58994]
def posList : List (Nat × Nat) := [(58801, 2), (58802, 2), (58805, 1), (58807, 3), (58810, 2), (58811, 2), (58813, 1), (58814, 3), (58821, 1), (58822, 1), (58823, 1), (58827, 2), (58829, 1), (58830, 1), (58831, 1), (58834, 2), (58837, 1), (58838, 1), (58839, 1), (58841, 2), (58845, 1), (58846, 1), (58847, 1), (58853, 1), (58854, 3), (58855, 1), (58857, 2), (58859, 2), (58861, 1), (58862, 1), (58863, 1), (58865, 2), (58871, 1), (58873, 4), (58877, 1), (58879, 3), (58881, 2), (58885, 1), (58886, 1), (58889, 2), (58893, 1), (58894, 1), (58895, 1), (58897, 2), (58901, 1), (58902, 3), (58903, 3), (58909, 1), (58910, 1), (58911, 3), (58913, 2), (58917, 1), (58918, 3), (58919, 1), (58921, 2), (58922, 2), (58926, 1), (58929, 2), (58930, 2), (58931, 2), (58933, 1), (58934, 1), (58935, 1), (58937, 2), (58939, 2), (58942, 1), (58943, 1), (58945, 2), (58946, 2), (58949, 1), (58951, 3), (58954, 2), (58957, 1), (58958, 1), (58961, 2), (58965, 1), (58966, 1), (58967, 1), (58969, 2), (58973, 3), (58974, 1), (58982, 1), (58983, 1), (58987, 2), (58990, 1), (58991, 1), (58993, 2), (58997, 1), (58998, 1), (58999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero295F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos295F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck295F

#print axioms MonskyCheck295F.sel_zero295F
#print axioms MonskyCheck295F.sel_pos295F
