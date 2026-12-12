/-
  bsd/MonskyCheck265F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 52801 ≤ n ≤ 53000, the lists of
  bsd/MonskyCheck265, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero265F   s₂(n) = 0 for every n in zeroList
    sel_pos265F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck265F
open MonskyCheck MonskyFast

def zeroList : List Nat := [52801, 52809, 52818, 52826, 52827, 52835, 52843, 52859, 52874, 52881, 52883, 52890, 52891, 52905, 52906, 52914, 52922, 52953, 52955, 52961, 52962, 52963, 52970, 52971, 52977, 52987, 52995]
def posList : List (Nat × Nat) := [(52802, 2), (52805, 1), (52806, 1), (52807, 1), (52810, 2), (52811, 2), (52813, 1), (52814, 1), (52815, 1), (52817, 2), (52819, 2), (52823, 1), (52829, 1), (52831, 1), (52833, 2), (52834, 2), (52837, 1), (52838, 1), (52841, 2), (52842, 2), (52845, 1), (52846, 1), (52847, 1), (52849, 4), (52851, 2), (52853, 3), (52854, 3), (52858, 2), (52861, 1), (52862, 1), (52863, 1), (52865, 2), (52867, 2), (52869, 1), (52870, 1), (52873, 2), (52878, 1), (52879, 1), (52882, 4), (52885, 1), (52886, 1), (52889, 2), (52894, 1), (52895, 1), (52898, 2), (52899, 2), (52901, 1), (52903, 1), (52907, 2), (52909, 1), (52910, 1), (52913, 2), (52915, 2), (52917, 1), (52918, 1), (52919, 1), (52921, 2), (52923, 2), (52926, 1), (52927, 3), (52930, 2), (52931, 2), (52933, 1), (52934, 1), (52935, 3), (52937, 2), (52939, 2), (52941, 3), (52942, 1), (52943, 1), (52945, 2), (52946, 2), (52949, 3), (52951, 1), (52954, 2), (52957, 1), (52958, 1), (52959, 1), (52966, 1), (52967, 1), (52973, 1), (52978, 2), (52979, 2), (52981, 1), (52982, 3), (52985, 2), (52986, 2), (52989, 1), (52990, 1), (52991, 1), (52993, 2), (52994, 2), (52997, 1), (52999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero265F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos265F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck265F

#print axioms MonskyCheck265F.sel_zero265F
#print axioms MonskyCheck265F.sel_pos265F
