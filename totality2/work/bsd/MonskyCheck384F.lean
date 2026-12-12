/-
  bsd/MonskyCheck384F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 76601 ≤ n ≤ 76800, the lists of
  bsd/MonskyCheck384, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero384F   s₂(n) = 0 for every n in zeroList
    sel_pos384F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck384F
open MonskyCheck MonskyFast

def zeroList : List Nat := [76602, 76603, 76609, 76627, 76634, 76651, 76659, 76665, 76666, 76667, 76674, 76681, 76682, 76690, 76715, 76722, 76723, 76730, 76731, 76737, 76763, 76769, 76771, 76778, 76794]
def posList : List (Nat × Nat) := [(76601, 2), (76605, 1), (76606, 1), (76607, 1), (76610, 2), (76611, 2), (76613, 1), (76615, 1), (76618, 2), (76619, 2), (76621, 1), (76622, 1), (76623, 1), (76629, 3), (76630, 1), (76631, 1), (76633, 2), (76637, 1), (76638, 3), (76639, 1), (76641, 2), (76642, 2), (76643, 2), (76645, 3), (76646, 1), (76647, 1), (76649, 2), (76654, 1), (76655, 1), (76657, 2), (76658, 2), (76661, 1), (76663, 1), (76669, 1), (76670, 1), (76673, 2), (76677, 1), (76678, 1), (76679, 1), (76683, 2), (76686, 1), (76687, 1), (76691, 2), (76693, 1), (76694, 1), (76695, 1), (76697, 2), (76699, 2), (76701, 1), (76702, 1), (76703, 1), (76706, 2), (76709, 1), (76710, 1), (76711, 1), (76713, 2), (76717, 1), (76718, 1), (76719, 1), (76721, 4), (76727, 3), (76733, 1), (76735, 1), (76738, 2), (76739, 2), (76741, 1), (76742, 1), (76745, 2), (76746, 2), (76747, 2), (76749, 1), (76751, 3), (76753, 2), (76754, 2), (76755, 2), (76757, 1), (76758, 1), (76759, 1), (76762, 2), (76765, 1), (76766, 1), (76767, 1), (76773, 1), (76774, 1), (76777, 2), (76781, 1), (76782, 1), (76785, 2), (76786, 2), (76787, 2), (76789, 1), (76790, 1), (76791, 1), (76793, 2), (76795, 2), (76798, 1), (76799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero384F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos384F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck384F

#print axioms MonskyCheck384F.sel_zero384F
#print axioms MonskyCheck384F.sel_pos384F
