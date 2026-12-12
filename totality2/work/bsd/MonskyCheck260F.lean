/-
  bsd/MonskyCheck260F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 51801 ≤ n ≤ 52000, the lists of
  bsd/MonskyCheck260, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero260F   s₂(n) = 0 for every n in zeroList
    sel_pos260F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck260F
open MonskyCheck MonskyFast

def zeroList : List Nat := [51801, 51802, 51803, 51810, 51811, 51819, 51827, 51834, 51843, 51851, 51859, 51865, 51866, 51873, 51874, 51882, 51889, 51890, 51897, 51899, 51905, 51907, 51914, 51915, 51922, 51931, 51945, 51947, 51953, 51961, 51962, 51963, 51969, 51970, 51971, 51979, 51987, 51994]
def posList : List (Nat × Nat) := [(51805, 1), (51806, 1), (51807, 1), (51809, 2), (51814, 1), (51815, 1), (51817, 2), (51818, 2), (51821, 1), (51823, 1), (51826, 2), (51829, 1), (51830, 1), (51833, 2), (51835, 2), (51837, 1), (51838, 1), (51839, 1), (51841, 2), (51845, 3), (51846, 3), (51847, 1), (51853, 1), (51854, 1), (51855, 1), (51857, 2), (51861, 1), (51862, 1), (51863, 1), (51869, 1), (51870, 1), (51871, 1), (51877, 1), (51878, 1), (51879, 1), (51881, 2), (51886, 1), (51887, 3), (51893, 1), (51895, 1), (51898, 2), (51901, 1), (51902, 1), (51906, 2), (51910, 1), (51911, 1), (51913, 2), (51917, 1), (51918, 1), (51919, 3), (51923, 2), (51926, 1), (51927, 1), (51929, 2), (51933, 3), (51934, 3), (51935, 1), (51937, 2), (51938, 2), (51941, 1), (51942, 3), (51943, 1), (51946, 2), (51949, 1), (51951, 1), (51954, 2), (51955, 2), (51958, 3), (51959, 1), (51965, 1), (51967, 1), (51973, 1), (51974, 1), (51977, 2), (51978, 2), (51981, 1), (51982, 3), (51983, 1), (51985, 2), (51986, 2), (51990, 1), (51991, 1), (51995, 2), (51997, 1), (51998, 1), (51999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero260F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos260F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck260F

#print axioms MonskyCheck260F.sel_zero260F
#print axioms MonskyCheck260F.sel_pos260F
