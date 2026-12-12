/-
  bsd/MonskyCheck54F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 10601 ≤ n ≤ 10800, the lists of
  bsd/MonskyCheck54, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero54F   s₂(n) = 0 for every n in zeroList
    sel_pos54F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck54F
open MonskyCheck MonskyFast

def zeroList : List Nat := [10610, 10617, 10618, 10627, 10634, 10641, 10643, 10651, 10659, 10666, 10667, 10681, 10689, 10690, 10691, 10697, 10698, 10706, 10713, 10714, 10715, 10722, 10723, 10739, 10745, 10754, 10762, 10763, 10771, 10778, 10779, 10793, 10794, 10795]
def posList : List (Nat × Nat) := [(10601, 2), (10603, 2), (10605, 1), (10606, 1), (10607, 1), (10613, 1), (10614, 1), (10615, 1), (10619, 2), (10621, 1), (10622, 1), (10623, 1), (10626, 2), (10630, 1), (10631, 1), (10635, 2), (10637, 1), (10639, 1), (10642, 2), (10645, 3), (10646, 1), (10649, 2), (10653, 1), (10654, 1), (10655, 1), (10657, 2), (10661, 1), (10662, 3), (10663, 1), (10669, 1), (10670, 1), (10671, 1), (10673, 2), (10677, 1), (10678, 1), (10679, 1), (10685, 1), (10686, 1), (10687, 1), (10694, 1), (10695, 1), (10699, 2), (10702, 1), (10703, 1), (10705, 2), (10707, 2), (10709, 1), (10711, 1), (10717, 1), (10718, 3), (10721, 2), (10726, 1), (10727, 3), (10729, 2), (10730, 2), (10733, 1), (10734, 1), (10735, 1), (10738, 2), (10741, 1), (10742, 3), (10743, 1), (10747, 2), (10749, 1), (10751, 1), (10753, 2), (10757, 1), (10758, 1), (10759, 3), (10761, 2), (10765, 1), (10766, 1), (10767, 1), (10770, 2), (10774, 1), (10777, 2), (10781, 1), (10783, 1), (10785, 2), (10786, 2), (10787, 2), (10789, 1), (10790, 1), (10797, 1), (10798, 1), (10799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero54F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos54F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck54F

#print axioms MonskyCheck54F.sel_zero54F
#print axioms MonskyCheck54F.sel_pos54F
