/-
  bsd/MonskyCheck484F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 96601 ≤ n ≤ 96800, the lists of
  bsd/MonskyCheck484, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero484F   s₂(n) = 0 for every n in zeroList
    sel_pos484F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck484F
open MonskyCheck MonskyFast

def zeroList : List Nat := [96603, 96609, 96610, 96611, 96619, 96634, 96643, 96666, 96667, 96681, 96682, 96698, 96729, 96731, 96738, 96739, 96747, 96753, 96755, 96763, 96770, 96778, 96779, 96787, 96793, 96794]
def posList : List (Nat × Nat) := [(96601, 2), (96602, 2), (96607, 3), (96613, 1), (96614, 1), (96617, 2), (96618, 2), (96621, 1), (96622, 1), (96623, 1), (96626, 2), (96627, 2), (96629, 3), (96630, 1), (96631, 3), (96635, 2), (96637, 3), (96638, 1), (96639, 1), (96641, 4), (96645, 1), (96646, 1), (96647, 1), (96649, 2), (96653, 1), (96654, 1), (96655, 1), (96657, 2), (96658, 2), (96659, 2), (96661, 1), (96662, 3), (96663, 1), (96665, 2), (96670, 1), (96671, 1), (96673, 2), (96674, 2), (96683, 2), (96685, 3), (96686, 1), (96689, 2), (96690, 2), (96691, 2), (96693, 1), (96694, 1), (96695, 1), (96697, 2), (96699, 2), (96701, 1), (96702, 1), (96703, 1), (96706, 2), (96707, 2), (96709, 3), (96710, 1), (96711, 1), (96713, 2), (96717, 3), (96718, 1), (96719, 3), (96722, 2), (96727, 1), (96730, 2), (96733, 1), (96734, 1), (96735, 1), (96737, 2), (96742, 1), (96743, 1), (96745, 2), (96749, 1), (96751, 1), (96754, 2), (96757, 1), (96758, 1), (96761, 2), (96762, 2), (96765, 1), (96766, 1), (96767, 1), (96769, 2), (96771, 2), (96773, 1), (96781, 3), (96782, 3), (96783, 1), (96785, 2), (96789, 1), (96790, 1), (96791, 3), (96797, 1), (96798, 1), (96799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero484F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos484F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck484F

#print axioms MonskyCheck484F.sel_zero484F
#print axioms MonskyCheck484F.sel_pos484F
