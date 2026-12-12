/-
  bsd/MonskyCheck894F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 178601 ≤ n ≤ 178800, the lists of
  bsd/MonskyCheck894, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero894F   s₂(n) = 0 for every n in zeroList
    sel_pos894F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck894F
open MonskyCheck MonskyFast

def zeroList : List Nat := [178603, 178617, 178619, 178626, 178627, 178634, 178635, 178642, 178643, 178649, 178651, 178657, 178666, 178673, 178683, 178690, 178691, 178705, 178706, 178715, 178723, 178730, 178737, 178739, 178745, 178754, 178755, 178761, 178762, 178770, 178778, 178787]
def posList : List (Nat × Nat) := [(178601, 2), (178606, 1), (178607, 1), (178609, 2), (178610, 2), (178611, 2), (178613, 1), (178615, 1), (178618, 2), (178621, 1), (178622, 1), (178629, 1), (178630, 1), (178631, 3), (178637, 1), (178638, 1), (178639, 1), (178645, 3), (178646, 1), (178647, 1), (178653, 1), (178655, 1), (178658, 2), (178661, 1), (178662, 1), (178663, 1), (178665, 2), (178667, 2), (178669, 1), (178670, 1), (178671, 1), (178674, 2), (178678, 1), (178679, 1), (178681, 2), (178682, 2), (178685, 1), (178687, 1), (178689, 2), (178693, 1), (178694, 1), (178697, 2), (178698, 2), (178699, 2), (178701, 1), (178702, 3), (178707, 2), (178709, 1), (178710, 3), (178711, 1), (178714, 2), (178718, 1), (178719, 1), (178721, 2), (178726, 1), (178727, 1), (178729, 2), (178733, 1), (178734, 1), (178735, 1), (178738, 2), (178741, 1), (178742, 1), (178743, 1), (178747, 2), (178751, 1), (178753, 2), (178757, 1), (178759, 3), (178763, 2), (178765, 1), (178769, 2), (178773, 1), (178774, 1), (178777, 2), (178779, 2), (178781, 1), (178782, 1), (178783, 1), (178786, 2), (178789, 3), (178790, 1), (178791, 1), (178793, 2), (178795, 2), (178797, 1), (178798, 1), (178799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero894F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos894F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck894F

#print axioms MonskyCheck894F.sel_zero894F
#print axioms MonskyCheck894F.sel_pos894F
