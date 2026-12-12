/-
  bsd/MonskyCheck340F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 67801 ≤ n ≤ 68000, the lists of
  bsd/MonskyCheck340, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero340F   s₂(n) = 0 for every n in zeroList
    sel_pos340F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck340F
open MonskyCheck MonskyFast

def zeroList : List Nat := [67803, 67810, 67811, 67818, 67819, 67826, 67835, 67841, 67843, 67849, 67857, 67858, 67866, 67867, 67882, 67883, 67890, 67891, 67897, 67906, 67929, 67930, 67931, 67939, 67945, 67946, 67947, 67953, 67954, 67969, 67971, 67979, 67987, 67994]
def posList : List (Nat × Nat) := [(67801, 2), (67802, 2), (67805, 3), (67807, 1), (67809, 2), (67813, 1), (67814, 1), (67817, 2), (67821, 1), (67822, 1), (67823, 3), (67827, 2), (67829, 1), (67830, 1), (67831, 1), (67834, 2), (67837, 1), (67838, 1), (67839, 1), (67845, 1), (67846, 1), (67847, 3), (67853, 1), (67854, 1), (67855, 1), (67859, 2), (67861, 1), (67862, 1), (67863, 1), (67870, 1), (67871, 1), (67873, 2), (67874, 2), (67877, 1), (67879, 3), (67885, 1), (67886, 1), (67889, 2), (67893, 1), (67894, 3), (67895, 1), (67898, 2), (67899, 2), (67901, 1), (67902, 1), (67903, 1), (67907, 2), (67909, 1), (67910, 1), (67911, 1), (67913, 4), (67917, 1), (67918, 1), (67919, 3), (67921, 2), (67922, 2), (67926, 1), (67927, 1), (67933, 1), (67934, 1), (67935, 1), (67937, 2), (67942, 3), (67943, 1), (67949, 1), (67951, 1), (67955, 2), (67957, 1), (67958, 3), (67961, 2), (67962, 4), (67965, 1), (67966, 1), (67967, 1), (67970, 2), (67973, 1), (67974, 3), (67978, 2), (67981, 1), (67982, 1), (67983, 1), (67985, 2), (67989, 1), (67990, 1), (67991, 1), (67993, 2), (67997, 3), (67998, 1), (67999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero340F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos340F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck340F

#print axioms MonskyCheck340F.sel_zero340F
#print axioms MonskyCheck340F.sel_pos340F
