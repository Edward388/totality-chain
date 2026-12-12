/-
  bsd/MonskyCheck630F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 125801 ≤ n ≤ 126000, the lists of
  bsd/MonskyCheck630, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero630F   s₂(n) = 0 for every n in zeroList
    sel_pos630F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck630F
open MonskyCheck MonskyFast

def zeroList : List Nat := [125803, 125810, 125817, 125818, 125819, 125826, 125827, 125834, 125841, 125843, 125851, 125866, 125867, 125873, 125889, 125890, 125898, 125899, 125906, 125907, 125914, 125915, 125923, 125947, 125962, 125963, 125970, 125978, 125995]
def posList : List (Nat × Nat) := [(125801, 2), (125805, 1), (125806, 1), (125807, 1), (125809, 4), (125813, 1), (125814, 1), (125815, 1), (125821, 1), (125822, 1), (125823, 1), (125830, 1), (125831, 1), (125833, 2), (125835, 2), (125837, 1), (125839, 3), (125842, 2), (125845, 3), (125846, 1), (125849, 2), (125853, 1), (125854, 1), (125855, 1), (125857, 2), (125858, 2), (125859, 2), (125861, 1), (125862, 1), (125863, 1), (125869, 1), (125870, 3), (125871, 1), (125877, 1), (125878, 1), (125879, 1), (125882, 2), (125885, 3), (125886, 1), (125887, 1), (125893, 1), (125894, 3), (125895, 1), (125897, 2), (125903, 1), (125909, 1), (125911, 3), (125917, 1), (125918, 1), (125921, 2), (125922, 2), (125926, 1), (125927, 1), (125929, 2), (125931, 2), (125933, 1), (125934, 1), (125935, 3), (125938, 2), (125941, 1), (125942, 1), (125943, 1), (125945, 2), (125949, 1), (125951, 1), (125953, 2), (125954, 2), (125957, 3), (125958, 1), (125959, 1), (125965, 1), (125966, 1), (125967, 1), (125969, 2), (125971, 2), (125974, 1), (125977, 2), (125981, 1), (125983, 3), (125985, 2), (125986, 2), (125987, 2), (125990, 1), (125993, 2), (125994, 2), (125997, 1), (125998, 1), (125999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero630F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos630F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck630F

#print axioms MonskyCheck630F.sel_zero630F
#print axioms MonskyCheck630F.sel_pos630F
