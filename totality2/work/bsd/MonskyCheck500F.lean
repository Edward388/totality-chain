/-
  bsd/MonskyCheck500F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 99801 ≤ n ≤ 100000, the lists of
  bsd/MonskyCheck500, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero500F   s₂(n) = 0 for every n in zeroList
    sel_pos500F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck500F
open MonskyCheck MonskyFast

def zeroList : List Nat := [99802, 99803, 99811, 99818, 99827, 99843, 99849, 99859, 99883, 99897, 99906, 99907, 99914, 99923, 99930, 99938, 99970, 99971, 99979, 99987, 99993, 99995]
def posList : List (Nat × Nat) := [(99805, 3), (99806, 1), (99807, 1), (99809, 2), (99814, 1), (99815, 1), (99817, 2), (99821, 1), (99822, 1), (99823, 1), (99826, 2), (99829, 1), (99830, 1), (99831, 1), (99833, 2), (99834, 2), (99835, 2), (99838, 1), (99839, 1), (99841, 2), (99842, 2), (99845, 1), (99847, 3), (99851, 2), (99853, 1), (99854, 1), (99857, 2), (99858, 2), (99861, 1), (99863, 1), (99865, 2), (99866, 2), (99867, 2), (99869, 1), (99870, 1), (99871, 1), (99874, 2), (99877, 1), (99878, 1), (99881, 2), (99885, 1), (99886, 1), (99887, 1), (99889, 2), (99890, 2), (99893, 1), (99894, 1), (99895, 1), (99898, 2), (99899, 2), (99901, 1), (99902, 1), (99903, 1), (99905, 2), (99910, 1), (99913, 2), (99915, 2), (99917, 3), (99919, 1), (99921, 2), (99922, 2), (99926, 3), (99929, 2), (99931, 2), (99933, 1), (99934, 1), (99935, 1), (99939, 2), (99941, 1), (99942, 3), (99943, 1), (99947, 2), (99949, 1), (99951, 1), (99953, 2), (99955, 2), (99957, 1), (99958, 1), (99959, 1), (99961, 2), (99962, 2), (99965, 1), (99966, 1), (99967, 3), (99969, 2), (99973, 1), (99974, 1), (99977, 4), (99978, 2), (99982, 1), (99983, 1), (99985, 2), (99986, 2), (99989, 1), (99991, 1), (99998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero500F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos500F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck500F

#print axioms MonskyCheck500F.sel_zero500F
#print axioms MonskyCheck500F.sel_pos500F
