/-
  bsd/MonskyCheck170F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 33801 ≤ n ≤ 34000, the lists of
  bsd/MonskyCheck170, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero170F   s₂(n) = 0 for every n in zeroList
    sel_pos170F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck170F
open MonskyCheck MonskyFast

def zeroList : List Nat := [33801, 33802, 33811, 33818, 33819, 33826, 33827, 33835, 33841, 33843, 33851, 33866, 33873, 33882, 33890, 33891, 33897, 33898, 33906, 33907, 33913, 33923, 33931, 33945, 33946, 33953, 33954, 33962, 33963, 33970, 33978, 33985, 33995]
def posList : List (Nat × Nat) := [(33803, 2), (33805, 3), (33806, 1), (33807, 1), (33809, 2), (33814, 1), (33815, 1), (33817, 2), (33821, 1), (33823, 1), (33829, 1), (33830, 1), (33833, 2), (33834, 2), (33837, 1), (33838, 3), (33839, 1), (33842, 2), (33845, 1), (33846, 3), (33847, 1), (33853, 1), (33854, 1), (33855, 1), (33857, 2), (33861, 1), (33862, 1), (33863, 1), (33865, 4), (33869, 1), (33870, 3), (33871, 1), (33874, 2), (33877, 1), (33878, 1), (33879, 1), (33881, 4), (33883, 2), (33886, 1), (33887, 3), (33889, 2), (33893, 1), (33895, 1), (33899, 2), (33901, 3), (33902, 1), (33905, 2), (33909, 1), (33910, 1), (33911, 1), (33914, 2), (33915, 2), (33917, 3), (33918, 1), (33919, 1), (33922, 2), (33926, 1), (33927, 1), (33929, 2), (33933, 1), (33935, 1), (33937, 2), (33938, 2), (33941, 1), (33942, 1), (33943, 1), (33947, 2), (33949, 3), (33951, 1), (33955, 2), (33958, 1), (33959, 1), (33961, 2), (33965, 1), (33967, 1), (33971, 2), (33973, 1), (33974, 1), (33977, 2), (33979, 2), (33981, 3), (33982, 1), (33983, 1), (33986, 2), (33987, 2), (33989, 3), (33990, 1), (33991, 1), (33994, 2), (33997, 1), (33998, 1), (33999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero170F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos170F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck170F

#print axioms MonskyCheck170F.sel_zero170F
#print axioms MonskyCheck170F.sel_pos170F
