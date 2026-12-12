/-
  bsd/MonskyCheck765F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 152801 ≤ n ≤ 153000, the lists of
  bsd/MonskyCheck765, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero765F   s₂(n) = 0 for every n in zeroList
    sel_pos765F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck765F
open MonskyCheck MonskyFast

def zeroList : List Nat := [152801, 152803, 152810, 152818, 152819, 152826, 152827, 152834, 152835, 152841, 152842, 152843, 152851, 152858, 152866, 152867, 152891, 152899, 152906, 152907, 152913, 152914, 152922, 152931, 152938, 152939, 152947, 152961, 152963, 152977, 152979, 152985, 152986, 152987, 152995]
def posList : List (Nat × Nat) := [(152805, 1), (152806, 1), (152807, 3), (152809, 2), (152813, 3), (152814, 1), (152815, 1), (152817, 2), (152821, 1), (152822, 3), (152830, 1), (152833, 2), (152837, 1), (152839, 1), (152845, 1), (152846, 1), (152849, 2), (152853, 1), (152854, 1), (152855, 1), (152857, 2), (152859, 2), (152861, 1), (152862, 3), (152863, 1), (152869, 1), (152870, 1), (152871, 1), (152873, 2), (152877, 1), (152878, 1), (152879, 1), (152882, 2), (152885, 1), (152886, 3), (152887, 3), (152889, 2), (152890, 2), (152893, 1), (152894, 1), (152895, 1), (152897, 2), (152898, 2), (152902, 1), (152903, 1), (152905, 2), (152909, 1), (152911, 1), (152915, 2), (152917, 3), (152918, 1), (152921, 2), (152923, 2), (152926, 1), (152927, 1), (152930, 2), (152933, 1), (152934, 3), (152935, 1), (152941, 1), (152942, 1), (152943, 1), (152949, 1), (152951, 1), (152953, 2), (152954, 2), (152957, 1), (152958, 1), (152959, 1), (152962, 2), (152965, 1), (152966, 1), (152967, 1), (152969, 2), (152970, 2), (152974, 1), (152981, 1), (152983, 1), (152989, 1), (152990, 1), (152993, 2), (152994, 2), (152997, 1), (152998, 3), (152999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero765F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos765F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck765F

#print axioms MonskyCheck765F.sel_zero765F
#print axioms MonskyCheck765F.sel_pos765F
