/-
  bsd/MonskyCheck275F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 54801 ≤ n ≤ 55000, the lists of
  bsd/MonskyCheck275, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero275F   s₂(n) = 0 for every n in zeroList
    sel_pos275F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck275F
open MonskyCheck MonskyFast

def zeroList : List Nat := [54802, 54803, 54811, 54827, 54835, 54849, 54851, 54857, 54858, 54859, 54874, 54883, 54889, 54890, 54906, 54907, 54915, 54921, 54922, 54923, 54930, 54931, 54938, 54946, 54947, 54953, 54970, 54971, 54979, 54985, 54987, 54993, 54995]
def posList : List (Nat × Nat) := [(54805, 1), (54806, 1), (54807, 1), (54809, 2), (54814, 1), (54815, 1), (54817, 2), (54818, 2), (54821, 1), (54822, 1), (54823, 1), (54826, 2), (54829, 1), (54830, 1), (54833, 2), (54834, 2), (54838, 1), (54839, 1), (54841, 2), (54842, 2), (54843, 2), (54845, 1), (54847, 1), (54853, 1), (54854, 1), (54861, 1), (54862, 1), (54863, 1), (54865, 2), (54866, 2), (54867, 2), (54869, 1), (54870, 1), (54871, 1), (54877, 1), (54878, 1), (54879, 1), (54881, 2), (54885, 1), (54886, 1), (54887, 3), (54893, 3), (54894, 1), (54895, 1), (54897, 2), (54898, 2), (54899, 2), (54901, 1), (54902, 3), (54903, 1), (54905, 2), (54911, 1), (54913, 2), (54914, 2), (54917, 1), (54919, 1), (54926, 1), (54933, 1), (54935, 1), (54937, 2), (54939, 2), (54941, 1), (54942, 1), (54943, 3), (54949, 1), (54951, 1), (54955, 2), (54957, 1), (54958, 1), (54959, 1), (54961, 2), (54962, 2), (54965, 1), (54966, 1), (54967, 1), (54969, 2), (54973, 1), (54974, 1), (54977, 2), (54982, 1), (54983, 1), (54986, 2), (54989, 1), (54991, 3), (54994, 2), (54997, 1), (54998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero275F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos275F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck275F

#print axioms MonskyCheck275F.sel_zero275F
#print axioms MonskyCheck275F.sel_pos275F
