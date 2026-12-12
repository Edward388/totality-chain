/-
  bsd/MonskyCheck990F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 197801 ≤ n ≤ 198000, the lists of
  bsd/MonskyCheck990, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero990F   s₂(n) = 0 for every n in zeroList
    sel_pos990F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck990F
open MonskyCheck MonskyFast

def zeroList : List Nat := [197803, 197809, 197810, 197817, 197818, 197819, 197826, 197841, 197851, 197857, 197859, 197867, 197873, 197882, 197889, 197890, 197891, 197898, 197914, 197915, 197922, 197923, 197929, 197930, 197931, 197947, 197954, 197961, 197962, 197963, 197971, 197978, 197979, 197987, 197995]
def posList : List (Nat × Nat) := [(197801, 2), (197805, 1), (197806, 1), (197807, 1), (197814, 1), (197815, 1), (197821, 1), (197822, 1), (197823, 1), (197827, 2), (197830, 1), (197831, 1), (197833, 2), (197834, 2), (197837, 1), (197839, 1), (197842, 2), (197845, 3), (197849, 2), (197853, 1), (197854, 1), (197855, 1), (197858, 2), (197861, 3), (197863, 1), (197866, 2), (197869, 1), (197870, 1), (197871, 1), (197877, 1), (197878, 1), (197879, 1), (197881, 4), (197885, 1), (197886, 1), (197887, 1), (197893, 1), (197894, 1), (197895, 1), (197897, 2), (197902, 1), (197903, 1), (197905, 2), (197906, 2), (197907, 2), (197909, 1), (197913, 2), (197917, 1), (197918, 1), (197921, 2), (197926, 1), (197927, 1), (197933, 1), (197934, 1), (197935, 1), (197938, 2), (197939, 2), (197941, 1), (197942, 1), (197943, 1), (197945, 2), (197949, 1), (197951, 1), (197953, 2), (197957, 1), (197958, 1), (197959, 1), (197967, 1), (197969, 2), (197970, 2), (197974, 3), (197977, 2), (197981, 1), (197983, 1), (197985, 2), (197986, 2), (197989, 1), (197990, 1), (197993, 2), (197994, 2), (197997, 1), (197998, 1), (197999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero990F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos990F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck990F

#print axioms MonskyCheck990F.sel_zero990F
#print axioms MonskyCheck990F.sel_pos990F
