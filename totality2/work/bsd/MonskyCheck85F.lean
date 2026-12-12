/-
  bsd/MonskyCheck85F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 16801 ≤ n ≤ 17000, the lists of
  bsd/MonskyCheck85, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero85F   s₂(n) = 0 for every n in zeroList
    sel_pos85F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck85F
open MonskyCheck MonskyFast

def zeroList : List Nat := [16809, 16811, 16817, 16818, 16826, 16833, 16834, 16841, 16842, 16843, 16851, 16858, 16859, 16867, 16874, 16881, 16883, 16890, 16891, 16899, 16906, 16914, 16915, 16922, 16930, 16931, 16946, 16953, 16962, 16963, 16970, 16971, 16977, 16978, 16979, 16986, 16987, 16994, 16995]
def posList : List (Nat × Nat) := [(16801, 2), (16802, 2), (16805, 3), (16806, 1), (16813, 1), (16814, 3), (16815, 1), (16822, 1), (16823, 1), (16827, 2), (16829, 1), (16831, 1), (16835, 2), (16837, 3), (16838, 1), (16845, 1), (16846, 1), (16847, 1), (16849, 2), (16853, 1), (16855, 1), (16861, 3), (16862, 1), (16863, 1), (16865, 2), (16869, 1), (16870, 1), (16871, 1), (16873, 2), (16877, 1), (16878, 1), (16879, 1), (16882, 2), (16885, 1), (16886, 1), (16887, 3), (16889, 2), (16894, 1), (16895, 3), (16897, 2), (16898, 2), (16901, 1), (16903, 1), (16907, 2), (16909, 1), (16910, 1), (16913, 2), (16917, 1), (16918, 1), (16919, 3), (16921, 2), (16923, 2), (16926, 1), (16927, 1), (16933, 1), (16934, 1), (16935, 3), (16937, 2), (16939, 2), (16941, 1), (16942, 1), (16943, 1), (16945, 2), (16949, 1), (16951, 1), (16955, 2), (16957, 1), (16958, 1), (16959, 1), (16961, 2), (16966, 1), (16969, 2), (16973, 1), (16981, 1), (16982, 1), (16985, 2), (16989, 1), (16990, 1), (16991, 1), (16993, 2), (16997, 1), (16998, 3), (16999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero85F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos85F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck85F

#print axioms MonskyCheck85F.sel_zero85F
#print axioms MonskyCheck85F.sel_pos85F
