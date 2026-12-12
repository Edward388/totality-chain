/-
  bsd/MonskyCheck290F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 57801 ≤ n ≤ 58000, the lists of
  bsd/MonskyCheck290, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero290F   s₂(n) = 0 for every n in zeroList
    sel_pos290F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck290F
open MonskyCheck MonskyFast

def zeroList : List Nat := [57801, 57802, 57803, 57810, 57818, 57826, 57858, 57859, 57866, 57867, 57873, 57874, 57882, 57890, 57898, 57899, 57914, 57923, 57937, 57938, 57945, 57947, 57954, 57955, 57970, 57971, 57979, 57993, 57994, 57995]
def posList : List (Nat × Nat) := [(57805, 1), (57806, 1), (57809, 2), (57811, 2), (57813, 1), (57814, 3), (57815, 3), (57817, 2), (57819, 2), (57821, 1), (57822, 1), (57823, 1), (57827, 2), (57829, 1), (57830, 1), (57831, 1), (57833, 2), (57835, 2), (57837, 1), (57839, 1), (57841, 2), (57842, 2), (57845, 1), (57846, 1), (57847, 1), (57849, 2), (57851, 2), (57853, 1), (57854, 1), (57855, 1), (57857, 2), (57862, 1), (57863, 1), (57865, 2), (57871, 1), (57877, 1), (57878, 1), (57881, 2), (57883, 2), (57885, 1), (57886, 1), (57887, 1), (57889, 2), (57891, 2), (57893, 1), (57894, 3), (57895, 1), (57901, 1), (57902, 1), (57903, 1), (57905, 2), (57907, 2), (57909, 1), (57910, 1), (57911, 1), (57913, 2), (57917, 1), (57919, 1), (57921, 2), (57922, 2), (57926, 3), (57927, 1), (57929, 2), (57930, 2), (57931, 2), (57934, 1), (57935, 1), (57939, 2), (57941, 1), (57943, 1), (57946, 2), (57949, 1), (57953, 2), (57957, 1), (57958, 1), (57961, 2), (57962, 2), (57965, 1), (57966, 1), (57973, 1), (57974, 1), (57977, 2), (57981, 1), (57982, 1), (57983, 1), (57985, 2), (57986, 2), (57989, 1), (57990, 1), (57991, 1), (57997, 1), (57998, 3), (57999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero290F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos290F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck290F

#print axioms MonskyCheck290F.sel_zero290F
#print axioms MonskyCheck290F.sel_pos290F
