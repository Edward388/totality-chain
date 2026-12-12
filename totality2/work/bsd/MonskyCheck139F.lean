/-
  bsd/MonskyCheck139F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 27601 ≤ n ≤ 27800, the lists of
  bsd/MonskyCheck139, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero139F   s₂(n) = 0 for every n in zeroList
    sel_pos139F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck139F
open MonskyCheck MonskyFast

def zeroList : List Nat := [27602, 27609, 27610, 27611, 27618, 27619, 27626, 27627, 27633, 27635, 27641, 27642, 27649, 27658, 27659, 27665, 27667, 27681, 27690, 27691, 27698, 27705, 27706, 27714, 27715, 27721, 27722, 27730, 27731, 27739, 27754, 27755, 27763, 27770, 27771, 27779, 27786, 27794, 27795]
def posList : List (Nat × Nat) := [(27601, 2), (27605, 3), (27606, 3), (27607, 1), (27613, 3), (27614, 1), (27615, 1), (27617, 2), (27622, 1), (27623, 1), (27629, 1), (27631, 1), (27634, 4), (27637, 3), (27638, 1), (27643, 2), (27645, 1), (27646, 3), (27647, 1), (27651, 2), (27653, 1), (27654, 1), (27655, 1), (27661, 1), (27662, 1), (27663, 1), (27669, 1), (27670, 1), (27671, 1), (27673, 2), (27674, 2), (27677, 3), (27678, 1), (27679, 3), (27682, 2), (27683, 2), (27686, 1), (27687, 1), (27689, 2), (27694, 1), (27695, 1), (27697, 2), (27699, 2), (27701, 1), (27703, 1), (27707, 2), (27710, 1), (27713, 2), (27717, 1), (27718, 1), (27719, 1), (27723, 2), (27726, 1), (27727, 1), (27733, 1), (27737, 2), (27741, 1), (27742, 1), (27743, 1), (27745, 2), (27746, 2), (27749, 1), (27751, 1), (27757, 3), (27758, 1), (27759, 1), (27761, 2), (27762, 2), (27766, 1), (27767, 1), (27769, 2), (27773, 1), (27777, 2), (27778, 2), (27781, 1), (27782, 1), (27785, 2), (27787, 2), (27789, 1), (27790, 1), (27791, 1), (27793, 2), (27798, 1), (27799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero139F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos139F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck139F

#print axioms MonskyCheck139F.sel_zero139F
#print axioms MonskyCheck139F.sel_pos139F
