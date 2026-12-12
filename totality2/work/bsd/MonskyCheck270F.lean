/-
  bsd/MonskyCheck270F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 53801 ≤ n ≤ 54000, the lists of
  bsd/MonskyCheck270, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero270F   s₂(n) = 0 for every n in zeroList
    sel_pos270F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck270F
open MonskyCheck MonskyFast

def zeroList : List Nat := [53801, 53810, 53817, 53819, 53826, 53827, 53834, 53835, 53866, 53867, 53891, 53899, 53913, 53915, 53922, 53923, 53930, 53938, 53939, 53953, 53954, 53961, 53962, 53963, 53987]
def posList : List (Nat × Nat) := [(53803, 2), (53805, 1), (53806, 1), (53807, 1), (53809, 2), (53813, 1), (53814, 1), (53815, 1), (53818, 2), (53821, 1), (53822, 3), (53823, 1), (53830, 1), (53831, 1), (53833, 2), (53837, 1), (53839, 1), (53841, 2), (53842, 2), (53843, 2), (53846, 1), (53849, 2), (53853, 1), (53854, 1), (53855, 1), (53857, 2), (53858, 2), (53859, 2), (53861, 1), (53862, 3), (53863, 1), (53869, 1), (53870, 1), (53871, 1), (53873, 2), (53877, 1), (53878, 1), (53879, 1), (53881, 2), (53882, 2), (53885, 3), (53886, 1), (53887, 1), (53889, 2), (53890, 2), (53893, 1), (53894, 1), (53895, 1), (53897, 2), (53898, 2), (53902, 1), (53903, 1), (53905, 2), (53906, 2), (53907, 2), (53909, 1), (53914, 2), (53917, 1), (53918, 1), (53921, 2), (53926, 1), (53927, 1), (53929, 2), (53931, 2), (53933, 1), (53934, 1), (53935, 1), (53941, 1), (53942, 1), (53943, 1), (53945, 2), (53947, 2), (53951, 1), (53957, 1), (53959, 1), (53965, 1), (53967, 1), (53969, 2), (53970, 2), (53971, 2), (53974, 1), (53977, 2), (53978, 2), (53979, 2), (53981, 1), (53983, 1), (53985, 2), (53986, 2), (53989, 1), (53990, 1), (53993, 2), (53994, 2), (53995, 2), (53997, 1), (53999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero270F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos270F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck270F

#print axioms MonskyCheck270F.sel_zero270F
#print axioms MonskyCheck270F.sel_pos270F
