/-
  bsd/MonskyCheck105F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 20801 ≤ n ≤ 21000, the lists of
  bsd/MonskyCheck105, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero105F   s₂(n) = 0 for every n in zeroList
    sel_pos105F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck105F
open MonskyCheck MonskyFast

def zeroList : List Nat := [20801, 20802, 20827, 20833, 20834, 20841, 20843, 20858, 20881, 20882, 20891, 20899, 20906, 20913, 20931, 20937, 20939, 20946, 20947, 20954, 20963, 20971, 20977, 20987, 20994, 20995]
def posList : List (Nat × Nat) := [(20803, 2), (20805, 1), (20806, 1), (20807, 1), (20809, 2), (20810, 2), (20811, 2), (20813, 1), (20814, 1), (20815, 1), (20818, 2), (20819, 2), (20821, 1), (20822, 1), (20823, 1), (20829, 1), (20830, 1), (20831, 1), (20837, 1), (20838, 1), (20839, 1), (20842, 2), (20845, 1), (20846, 1), (20847, 1), (20849, 2), (20851, 2), (20854, 1), (20855, 1), (20857, 2), (20859, 2), (20861, 1), (20863, 1), (20865, 2), (20866, 2), (20867, 2), (20869, 1), (20870, 1), (20873, 2), (20877, 1), (20878, 1), (20879, 1), (20883, 2), (20885, 1), (20887, 1), (20890, 2), (20893, 1), (20894, 1), (20895, 1), (20897, 2), (20901, 1), (20902, 1), (20903, 1), (20905, 2), (20909, 3), (20910, 1), (20911, 1), (20914, 2), (20915, 2), (20917, 3), (20918, 1), (20919, 1), (20921, 2), (20922, 2), (20926, 1), (20927, 1), (20929, 2), (20930, 2), (20935, 1), (20941, 1), (20942, 1), (20945, 2), (20949, 1), (20951, 1), (20953, 2), (20955, 2), (20957, 1), (20958, 1), (20959, 1), (20962, 2), (20965, 1), (20966, 1), (20967, 3), (20969, 2), (20973, 1), (20974, 1), (20978, 2), (20981, 1), (20982, 1), (20983, 1), (20985, 2), (20986, 2), (20989, 1), (20990, 1), (20991, 1), (20993, 2), (20998, 1), (20999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero105F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos105F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck105F

#print axioms MonskyCheck105F.sel_zero105F
#print axioms MonskyCheck105F.sel_pos105F
