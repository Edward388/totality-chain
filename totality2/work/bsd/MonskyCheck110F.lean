/-
  bsd/MonskyCheck110F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 21801 ≤ n ≤ 22000, the lists of
  bsd/MonskyCheck110, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero110F   s₂(n) = 0 for every n in zeroList
    sel_pos110F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck110F
open MonskyCheck MonskyFast

def zeroList : List Nat := [21802, 21803, 21818, 21842, 21849, 21851, 21857, 21858, 21859, 21882, 21890, 21898, 21899, 21907, 21914, 21921, 21923, 21930, 21931, 21946, 21954, 21962, 21971, 21979, 21993, 21994, 21995]
def posList : List (Nat × Nat) := [(21806, 1), (21809, 2), (21810, 2), (21811, 2), (21813, 1), (21814, 1), (21815, 1), (21817, 2), (21819, 2), (21821, 1), (21822, 1), (21823, 1), (21826, 2), (21827, 2), (21829, 1), (21830, 1), (21831, 1), (21833, 2), (21835, 2), (21837, 1), (21838, 1), (21839, 1), (21841, 2), (21845, 1), (21846, 1), (21847, 1), (21855, 1), (21862, 1), (21863, 1), (21865, 2), (21867, 2), (21869, 1), (21871, 1), (21873, 2), (21874, 2), (21877, 1), (21878, 1), (21881, 2), (21883, 2), (21885, 1), (21886, 1), (21887, 1), (21889, 2), (21891, 2), (21893, 1), (21894, 1), (21895, 3), (21902, 1), (21905, 2), (21909, 1), (21910, 1), (21911, 1), (21913, 2), (21917, 1), (21918, 1), (21919, 1), (21922, 4), (21926, 3), (21927, 1), (21929, 2), (21934, 1), (21935, 3), (21937, 2), (21938, 2), (21939, 2), (21941, 3), (21943, 1), (21945, 2), (21947, 2), (21949, 1), (21953, 2), (21955, 2), (21957, 1), (21958, 1), (21959, 3), (21961, 2), (21963, 2), (21965, 1), (21966, 1), (21967, 1), (21973, 1), (21974, 1), (21977, 2), (21981, 1), (21982, 1), (21983, 1), (21985, 2), (21986, 2), (21989, 1), (21990, 1), (21991, 1), (21997, 1), (21998, 3), (21999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero110F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos110F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck110F

#print axioms MonskyCheck110F.sel_zero110F
#print axioms MonskyCheck110F.sel_pos110F
