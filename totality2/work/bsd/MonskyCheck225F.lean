/-
  bsd/MonskyCheck225F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 44801 ≤ n ≤ 45000, the lists of
  bsd/MonskyCheck225, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero225F   s₂(n) = 0 for every n in zeroList
    sel_pos225F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck225F
open MonskyCheck MonskyFast

def zeroList : List Nat := [44817, 44819, 44826, 44827, 44833, 44834, 44841, 44843, 44851, 44858, 44859, 44867, 44889, 44897, 44905, 44906, 44907, 44915, 44923, 44929, 44930, 44931, 44938, 44939, 44961, 44963, 44971, 44978, 44979, 44987, 44994]
def posList : List (Nat × Nat) := [(44801, 2), (44803, 2), (44805, 1), (44806, 1), (44807, 1), (44809, 2), (44810, 2), (44813, 1), (44814, 1), (44815, 1), (44818, 2), (44821, 1), (44822, 1), (44823, 1), (44830, 1), (44831, 3), (44837, 3), (44839, 1), (44842, 2), (44845, 3), (44846, 1), (44849, 2), (44853, 1), (44854, 1), (44855, 1), (44857, 2), (44861, 1), (44862, 1), (44863, 1), (44866, 2), (44869, 1), (44870, 3), (44871, 1), (44873, 2), (44877, 3), (44878, 1), (44879, 1), (44881, 2), (44882, 2), (44885, 1), (44886, 1), (44887, 1), (44893, 1), (44894, 1), (44895, 1), (44898, 2), (44899, 2), (44902, 1), (44903, 1), (44909, 1), (44911, 3), (44913, 2), (44914, 2), (44917, 1), (44918, 1), (44921, 2), (44922, 2), (44926, 1), (44927, 1), (44934, 3), (44935, 1), (44941, 3), (44942, 1), (44943, 1), (44945, 2), (44947, 2), (44949, 1), (44951, 3), (44953, 2), (44957, 1), (44958, 1), (44959, 1), (44962, 2), (44966, 1), (44967, 3), (44969, 2), (44970, 2), (44974, 1), (44977, 4), (44981, 1), (44983, 1), (44985, 2), (44986, 2), (44989, 1), (44990, 1), (44993, 2), (44995, 2), (44997, 1), (44998, 1), (44999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero225F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos225F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck225F

#print axioms MonskyCheck225F.sel_zero225F
#print axioms MonskyCheck225F.sel_pos225F
