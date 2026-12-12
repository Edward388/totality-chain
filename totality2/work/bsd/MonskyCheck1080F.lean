/-
  bsd/MonskyCheck1080F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 215801 ≤ n ≤ 216000, the lists of
  bsd/MonskyCheck1080, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1080F   s₂(n) = 0 for every n in zeroList
    sel_pos1080F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1080F
open MonskyCheck MonskyFast

def zeroList : List Nat := [215817, 215819, 215827, 215841, 215842, 215843, 215851, 215858, 215866, 215881, 215882, 215889, 215890, 215891, 215897, 215898, 215899, 215907, 215913, 215914, 215922, 215938, 215939, 215947, 215954, 215961, 215962, 215963, 215970, 215978, 215979, 215987, 215995]
def posList : List (Nat × Nat) := [(215801, 2), (215803, 2), (215805, 1), (215806, 1), (215807, 1), (215809, 2), (215810, 2), (215814, 1), (215815, 1), (215821, 1), (215823, 1), (215826, 2), (215830, 1), (215831, 1), (215833, 2), (215834, 2), (215835, 2), (215837, 3), (215839, 1), (215846, 1), (215849, 4), (215853, 1), (215854, 1), (215855, 1), (215857, 2), (215859, 2), (215861, 3), (215862, 3), (215863, 1), (215867, 2), (215869, 1), (215870, 1), (215871, 1), (215873, 2), (215877, 1), (215879, 1), (215885, 1), (215886, 1), (215887, 1), (215893, 1), (215895, 3), (215902, 1), (215903, 1), (215905, 2), (215906, 4), (215909, 1), (215911, 1), (215915, 2), (215917, 3), (215918, 1), (215921, 2), (215923, 2), (215926, 1), (215927, 1), (215929, 2), (215930, 2), (215931, 2), (215933, 1), (215934, 1), (215935, 1), (215941, 1), (215942, 1), (215945, 2), (215949, 1), (215951, 3), (215953, 2), (215957, 1), (215958, 1), (215959, 1), (215965, 1), (215966, 1), (215967, 1), (215969, 2), (215971, 2), (215974, 3), (215977, 2), (215981, 1), (215983, 1), (215986, 2), (215989, 1), (215990, 1), (215993, 2), (215994, 2), (215997, 1), (215998, 1), (215999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1080F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1080F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1080F

#print axioms MonskyCheck1080F.sel_zero1080F
#print axioms MonskyCheck1080F.sel_pos1080F
