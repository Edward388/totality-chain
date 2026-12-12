/-
  bsd/MonskyCheck485F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 96801 ≤ n ≤ 97000, the lists of
  bsd/MonskyCheck485, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero485F   s₂(n) = 0 for every n in zeroList
    sel_pos485F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck485F
open MonskyCheck MonskyFast

def zeroList : List Nat := [96801, 96802, 96809, 96810, 96811, 96819, 96826, 96827, 96833, 96834, 96835, 96843, 96851, 96874, 96881, 96883, 96891, 96897, 96906, 96907, 96915, 96929, 96931, 96937, 96938, 96947, 96954, 96963, 96969, 96970, 96979, 96986, 96987]
def posList : List (Nat × Nat) := [(96803, 2), (96805, 1), (96806, 1), (96814, 1), (96817, 2), (96818, 2), (96821, 1), (96823, 1), (96829, 3), (96830, 1), (96838, 1), (96839, 1), (96841, 2), (96842, 2), (96845, 1), (96846, 1), (96847, 1), (96853, 1), (96854, 1), (96855, 1), (96857, 2), (96859, 2), (96861, 1), (96862, 1), (96863, 1), (96865, 2), (96866, 2), (96869, 3), (96870, 1), (96871, 1), (96877, 1), (96878, 1), (96879, 1), (96882, 2), (96886, 1), (96887, 3), (96889, 4), (96890, 2), (96893, 1), (96895, 1), (96898, 2), (96899, 2), (96901, 1), (96902, 1), (96905, 2), (96909, 1), (96910, 3), (96911, 1), (96913, 2), (96914, 2), (96917, 1), (96918, 1), (96919, 1), (96923, 2), (96926, 1), (96927, 1), (96933, 1), (96934, 1), (96935, 1), (96941, 1), (96942, 1), (96943, 1), (96945, 2), (96946, 2), (96949, 1), (96951, 1), (96953, 2), (96955, 2), (96958, 1), (96959, 1), (96961, 2), (96962, 2), (96965, 1), (96967, 1), (96973, 1), (96974, 1), (96977, 2), (96978, 2), (96981, 1), (96982, 1), (96983, 1), (96985, 2), (96989, 1), (96990, 1), (96991, 3), (96994, 2), (96995, 2), (96997, 1), (96998, 3), (96999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero485F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos485F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck485F

#print axioms MonskyCheck485F.sel_zero485F
#print axioms MonskyCheck485F.sel_pos485F
