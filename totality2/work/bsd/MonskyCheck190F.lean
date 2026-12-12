/-
  bsd/MonskyCheck190F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 37801 ≤ n ≤ 38000, the lists of
  bsd/MonskyCheck190, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero190F   s₂(n) = 0 for every n in zeroList
    sel_pos190F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck190F
open MonskyCheck MonskyFast

def zeroList : List Nat := [37810, 37811, 37833, 37834, 37835, 37842, 37843, 37851, 37857, 37874, 37898, 37906, 37907, 37915, 37922, 37923, 37930, 37931, 37937, 37938, 37939, 37946, 37947, 37961, 37963, 37969, 37970, 37977, 37978, 37979, 37987, 37995]
def posList : List (Nat × Nat) := [(37801, 2), (37802, 2), (37803, 2), (37805, 3), (37806, 1), (37807, 1), (37813, 1), (37814, 1), (37815, 3), (37817, 2), (37819, 2), (37821, 3), (37822, 1), (37823, 1), (37826, 2), (37829, 1), (37830, 1), (37831, 1), (37837, 1), (37838, 1), (37839, 1), (37841, 2), (37846, 1), (37847, 1), (37849, 2), (37853, 1), (37855, 1), (37858, 2), (37861, 1), (37862, 3), (37865, 2), (37866, 2), (37867, 2), (37869, 1), (37870, 1), (37871, 1), (37878, 1), (37879, 1), (37882, 2), (37883, 2), (37885, 1), (37886, 1), (37887, 3), (37889, 2), (37891, 2), (37893, 1), (37894, 1), (37895, 1), (37897, 2), (37901, 1), (37902, 1), (37903, 1), (37909, 1), (37910, 1), (37911, 1), (37913, 2), (37914, 2), (37918, 1), (37919, 1), (37921, 2), (37927, 1), (37929, 2), (37933, 1), (37934, 1), (37941, 1), (37942, 1), (37943, 1), (37945, 2), (37949, 1), (37951, 1), (37954, 2), (37955, 2), (37957, 1), (37958, 1), (37959, 1), (37965, 1), (37966, 1), (37967, 1), (37973, 3), (37974, 1), (37981, 1), (37982, 3), (37983, 1), (37985, 2), (37986, 2), (37990, 1), (37991, 1), (37993, 2), (37997, 1), (37999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero190F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos190F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck190F

#print axioms MonskyCheck190F.sel_zero190F
#print axioms MonskyCheck190F.sel_pos190F
