/-
  bsd/MonskyCheck399F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 79601 ≤ n ≤ 79800, the lists of
  bsd/MonskyCheck399, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero399F   s₂(n) = 0 for every n in zeroList
    sel_pos399F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck399F
open MonskyCheck MonskyFast

def zeroList : List Nat := [79602, 79603, 79610, 79611, 79617, 79627, 79634, 79635, 79642, 79651, 79658, 79666, 79667, 79673, 79683, 79689, 79691, 79699, 79706, 79730, 79737, 79738, 79746, 79754, 79755, 79762, 79770, 79786, 79787]
def posList : List (Nat × Nat) := [(79601, 2), (79606, 1), (79607, 1), (79609, 2), (79613, 1), (79615, 1), (79619, 2), (79621, 1), (79622, 1), (79626, 4), (79629, 1), (79630, 1), (79631, 1), (79633, 2), (79637, 1), (79638, 1), (79639, 3), (79643, 2), (79645, 1), (79646, 1), (79647, 1), (79649, 2), (79653, 1), (79654, 1), (79655, 3), (79657, 2), (79661, 3), (79662, 1), (79663, 1), (79665, 2), (79669, 1), (79670, 1), (79671, 1), (79678, 1), (79679, 1), (79681, 2), (79682, 2), (79685, 1), (79687, 1), (79690, 2), (79693, 1), (79694, 1), (79697, 2), (79698, 2), (79701, 1), (79702, 1), (79703, 1), (79705, 2), (79709, 3), (79710, 1), (79711, 1), (79714, 2), (79715, 2), (79717, 1), (79718, 1), (79719, 1), (79721, 2), (79726, 1), (79727, 1), (79729, 2), (79733, 1), (79734, 1), (79735, 1), (79741, 1), (79742, 1), (79743, 1), (79745, 4), (79747, 2), (79751, 3), (79753, 2), (79757, 1), (79759, 1), (79761, 2), (79765, 1), (79766, 1), (79769, 2), (79771, 2), (79773, 1), (79774, 1), (79777, 2), (79778, 4), (79779, 2), (79782, 3), (79783, 1), (79789, 3), (79790, 1), (79791, 1), (79793, 2), (79795, 2), (79797, 1), (79798, 3), (79799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero399F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos399F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck399F

#print axioms MonskyCheck399F.sel_zero399F
#print axioms MonskyCheck399F.sel_pos399F
