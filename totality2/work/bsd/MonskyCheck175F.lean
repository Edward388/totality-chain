/-
  bsd/MonskyCheck175F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 34801 ≤ n ≤ 35000, the lists of
  bsd/MonskyCheck175, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero175F   s₂(n) = 0 for every n in zeroList
    sel_pos175F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck175F
open MonskyCheck MonskyFast

def zeroList : List Nat := [34809, 34811, 34819, 34835, 34843, 34858, 34865, 34867, 34873, 34882, 34883, 34889, 34890, 34899, 34905, 34907, 34915, 34922, 34930, 34939, 34946, 34953, 34954, 34962, 34963, 34970, 34971, 34977, 34995]
def posList : List (Nat × Nat) := [(34801, 2), (34802, 2), (34805, 3), (34806, 1), (34807, 1), (34813, 1), (34815, 1), (34817, 2), (34818, 2), (34822, 1), (34823, 1), (34826, 2), (34827, 2), (34829, 1), (34831, 1), (34833, 2), (34834, 2), (34837, 1), (34838, 1), (34841, 2), (34842, 2), (34845, 1), (34846, 1), (34847, 1), (34849, 2), (34851, 2), (34853, 1), (34854, 1), (34855, 1), (34859, 2), (34861, 1), (34862, 1), (34863, 1), (34869, 1), (34870, 1), (34871, 1), (34874, 2), (34877, 1), (34878, 1), (34879, 1), (34881, 2), (34885, 1), (34886, 1), (34887, 1), (34891, 2), (34894, 1), (34895, 1), (34897, 2), (34898, 2), (34901, 3), (34903, 1), (34906, 2), (34909, 1), (34910, 1), (34913, 2), (34917, 1), (34918, 1), (34919, 1), (34921, 2), (34923, 2), (34926, 1), (34927, 1), (34931, 2), (34933, 3), (34934, 1), (34935, 3), (34941, 1), (34942, 1), (34943, 1), (34945, 4), (34949, 1), (34951, 3), (34955, 2), (34957, 1), (34958, 1), (34959, 1), (34961, 2), (34966, 1), (34967, 3), (34973, 3), (34978, 2), (34979, 2), (34981, 1), (34982, 1), (34985, 2), (34987, 2), (34989, 1), (34990, 1), (34991, 1), (34993, 2), (34994, 2), (34997, 1), (34998, 1), (34999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero175F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos175F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck175F

#print axioms MonskyCheck175F.sel_zero175F
#print axioms MonskyCheck175F.sel_pos175F
