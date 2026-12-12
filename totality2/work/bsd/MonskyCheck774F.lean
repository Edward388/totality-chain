/-
  bsd/MonskyCheck774F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 154601 ≤ n ≤ 154800, the lists of
  bsd/MonskyCheck774, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero774F   s₂(n) = 0 for every n in zeroList
    sel_pos774F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck774F
open MonskyCheck MonskyFast

def zeroList : List Nat := [154609, 154610, 154617, 154618, 154619, 154626, 154627, 154634, 154641, 154643, 154666, 154667, 154689, 154690, 154691, 154698, 154699, 154713, 154714, 154715, 154723, 154730, 154739, 154747, 154763, 154770, 154779, 154787, 154793, 154795]
def posList : List (Nat × Nat) := [(154601, 2), (154603, 2), (154605, 1), (154606, 3), (154607, 1), (154613, 1), (154614, 3), (154621, 1), (154622, 3), (154623, 1), (154631, 1), (154633, 2), (154637, 1), (154639, 1), (154642, 2), (154645, 1), (154646, 1), (154649, 2), (154651, 2), (154653, 1), (154654, 1), (154655, 1), (154657, 2), (154658, 2), (154659, 2), (154661, 1), (154662, 1), (154663, 1), (154669, 1), (154670, 1), (154671, 1), (154673, 2), (154677, 1), (154678, 1), (154679, 1), (154681, 2), (154682, 4), (154685, 1), (154686, 1), (154687, 1), (154694, 1), (154695, 1), (154702, 1), (154703, 1), (154705, 2), (154706, 2), (154707, 2), (154709, 1), (154711, 1), (154717, 1), (154718, 1), (154722, 2), (154726, 1), (154727, 1), (154729, 2), (154731, 2), (154733, 1), (154734, 1), (154735, 1), (154738, 2), (154741, 1), (154743, 1), (154745, 2), (154749, 1), (154751, 3), (154753, 2), (154754, 2), (154757, 1), (154758, 1), (154761, 2), (154762, 2), (154765, 1), (154766, 1), (154767, 1), (154769, 2), (154771, 2), (154774, 3), (154777, 2), (154778, 2), (154781, 1), (154783, 3), (154785, 2), (154786, 2), (154789, 1), (154790, 1), (154794, 2), (154797, 1), (154798, 3), (154799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero774F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos774F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck774F

#print axioms MonskyCheck774F.sel_zero774F
#print axioms MonskyCheck774F.sel_pos774F
