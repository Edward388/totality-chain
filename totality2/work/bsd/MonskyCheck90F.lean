/-
  bsd/MonskyCheck90F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 17801 ≤ n ≤ 18000, the lists of
  bsd/MonskyCheck90, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero90F   s₂(n) = 0 for every n in zeroList
    sel_pos90F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck90F
open MonskyCheck MonskyFast

def zeroList : List Nat := [17809, 17817, 17819, 17826, 17827, 17834, 17835, 17842, 17851, 17866, 17867, 17882, 17889, 17890, 17891, 17897, 17898, 17907, 17913, 17915, 17922, 17923, 17931, 17939, 17947, 17961, 17971, 17978, 17979, 17987, 17993]
def posList : List (Nat × Nat) := [(17801, 2), (17803, 2), (17805, 1), (17806, 1), (17807, 1), (17810, 2), (17813, 1), (17814, 1), (17815, 1), (17818, 2), (17821, 1), (17822, 1), (17823, 1), (17830, 1), (17831, 1), (17833, 2), (17837, 1), (17839, 1), (17841, 2), (17843, 2), (17845, 1), (17846, 1), (17849, 2), (17853, 1), (17854, 1), (17855, 1), (17857, 2), (17858, 2), (17859, 2), (17861, 1), (17862, 1), (17863, 1), (17869, 1), (17870, 1), (17871, 1), (17873, 2), (17877, 1), (17878, 1), (17879, 1), (17881, 2), (17886, 1), (17887, 3), (17893, 1), (17894, 1), (17895, 1), (17899, 2), (17902, 1), (17903, 1), (17905, 2), (17906, 2), (17909, 1), (17911, 1), (17917, 1), (17921, 2), (17926, 1), (17927, 1), (17929, 2), (17930, 2), (17933, 1), (17935, 1), (17938, 2), (17941, 1), (17942, 1), (17943, 1), (17945, 2), (17949, 3), (17951, 1), (17953, 2), (17954, 2), (17957, 1), (17958, 3), (17959, 1), (17962, 2), (17963, 2), (17965, 1), (17966, 1), (17967, 1), (17969, 2), (17970, 2), (17974, 1), (17977, 2), (17981, 1), (17985, 2), (17989, 1), (17990, 1), (17994, 2), (17995, 2), (17997, 1), (17998, 1), (17999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero90F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos90F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck90F

#print axioms MonskyCheck90F.sel_zero90F
#print axioms MonskyCheck90F.sel_pos90F
