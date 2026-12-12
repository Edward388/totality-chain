/-
  bsd/MonskyCheck114F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 22601 ≤ n ≤ 22800, the lists of
  bsd/MonskyCheck114, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero114F   s₂(n) = 0 for every n in zeroList
    sel_pos114F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck114F
open MonskyCheck MonskyFast

def zeroList : List Nat := [22610, 22619, 22634, 22641, 22643, 22651, 22657, 22667, 22674, 22690, 22691, 22699, 22722, 22730, 22731, 22739, 22746, 22755, 22771, 22778, 22787, 22794, 22795]
def posList : List (Nat × Nat) := [(22601, 2), (22602, 2), (22603, 2), (22605, 1), (22606, 1), (22607, 1), (22609, 2), (22611, 2), (22613, 1), (22614, 3), (22615, 1), (22618, 2), (22621, 1), (22622, 1), (22623, 1), (22629, 1), (22630, 1), (22631, 1), (22633, 2), (22637, 1), (22639, 1), (22642, 2), (22645, 1), (22647, 1), (22649, 2), (22654, 3), (22655, 1), (22658, 2), (22659, 2), (22661, 1), (22663, 1), (22665, 2), (22666, 2), (22669, 1), (22670, 1), (22673, 2), (22677, 1), (22678, 1), (22679, 1), (22681, 2), (22682, 2), (22683, 2), (22685, 1), (22686, 1), (22693, 1), (22694, 1), (22695, 1), (22697, 2), (22701, 1), (22702, 1), (22703, 3), (22705, 2), (22706, 2), (22709, 1), (22710, 1), (22711, 1), (22713, 2), (22714, 2), (22715, 2), (22717, 1), (22718, 1), (22719, 1), (22721, 2), (22723, 2), (22726, 1), (22727, 1), (22729, 2), (22733, 1), (22735, 1), (22737, 2), (22738, 2), (22741, 1), (22742, 1), (22745, 2), (22749, 1), (22751, 1), (22753, 2), (22754, 2), (22757, 1), (22758, 3), (22759, 1), (22762, 2), (22763, 4), (22765, 1), (22766, 1), (22767, 1), (22769, 2), (22773, 1), (22774, 3), (22777, 2), (22781, 1), (22782, 1), (22783, 1), (22786, 2), (22789, 1), (22790, 1), (22791, 1), (22793, 2), (22798, 1), (22799, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero114F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos114F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck114F

#print axioms MonskyCheck114F.sel_zero114F
#print axioms MonskyCheck114F.sel_pos114F
