/-
  bsd/MonskyCheck104F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 20601 ≤ n ≤ 20800, the lists of
  bsd/MonskyCheck104, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero104F   s₂(n) = 0 for every n in zeroList
    sel_pos104F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck104F
open MonskyCheck MonskyFast

def zeroList : List Nat := [20602, 20611, 20627, 20635, 20649, 20657, 20666, 20683, 20690, 20697, 20699, 20706, 20707, 20713, 20714, 20721, 20722, 20723, 20729, 20730, 20731, 20746, 20747, 20755, 20762, 20769, 20771, 20778, 20779, 20786, 20794]
def posList : List (Nat × Nat) := [(20603, 2), (20605, 1), (20606, 1), (20607, 1), (20609, 2), (20613, 1), (20614, 1), (20615, 1), (20617, 2), (20621, 1), (20622, 1), (20623, 1), (20626, 2), (20630, 1), (20633, 2), (20634, 2), (20638, 1), (20639, 1), (20641, 2), (20642, 2), (20643, 2), (20645, 3), (20647, 1), (20651, 2), (20653, 1), (20654, 3), (20658, 2), (20659, 2), (20661, 1), (20662, 1), (20663, 1), (20665, 2), (20669, 1), (20670, 1), (20671, 1), (20674, 2), (20677, 1), (20679, 1), (20681, 2), (20685, 1), (20686, 1), (20687, 3), (20689, 2), (20693, 1), (20694, 1), (20695, 1), (20698, 2), (20701, 1), (20702, 1), (20703, 1), (20705, 2), (20710, 1), (20711, 1), (20715, 2), (20717, 1), (20719, 1), (20726, 1), (20733, 1), (20734, 3), (20735, 1), (20737, 4), (20738, 2), (20739, 2), (20741, 1), (20742, 3), (20743, 1), (20749, 1), (20751, 1), (20753, 2), (20757, 1), (20758, 1), (20759, 1), (20761, 2), (20765, 1), (20766, 1), (20767, 1), (20770, 2), (20773, 1), (20774, 3), (20777, 2), (20782, 1), (20783, 3), (20785, 2), (20789, 1), (20791, 3), (20793, 2), (20795, 2), (20797, 1), (20798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero104F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos104F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck104F

#print axioms MonskyCheck104F.sel_zero104F
#print axioms MonskyCheck104F.sel_pos104F
