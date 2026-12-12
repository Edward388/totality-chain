/-
  bsd/MonskyCheck264F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 52601 ≤ n ≤ 52800, the lists of
  bsd/MonskyCheck264, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero264F   s₂(n) = 0 for every n in zeroList
    sel_pos264F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck264F
open MonskyCheck MonskyFast

def zeroList : List Nat := [52603, 52610, 52617, 52618, 52619, 52627, 52634, 52649, 52651, 52657, 52667, 52674, 52681, 52689, 52691, 52705, 52714, 52715, 52723, 52729, 52730, 52737, 52745, 52746, 52747, 52754, 52755, 52761, 52763, 52770, 52778, 52793]
def posList : List (Nat × Nat) := [(52601, 2), (52602, 2), (52606, 1), (52607, 1), (52609, 2), (52611, 2), (52613, 1), (52615, 1), (52621, 3), (52622, 1), (52629, 1), (52630, 1), (52631, 1), (52633, 2), (52637, 1), (52638, 1), (52639, 1), (52642, 2), (52643, 2), (52645, 3), (52646, 1), (52647, 1), (52653, 1), (52654, 3), (52655, 1), (52658, 4), (52661, 1), (52662, 3), (52663, 1), (52665, 2), (52666, 2), (52669, 1), (52670, 1), (52671, 1), (52673, 2), (52678, 1), (52679, 1), (52682, 2), (52683, 2), (52685, 1), (52687, 1), (52690, 2), (52693, 1), (52694, 1), (52697, 2), (52698, 2), (52699, 2), (52701, 1), (52702, 1), (52703, 3), (52707, 2), (52709, 1), (52710, 1), (52711, 1), (52717, 1), (52718, 1), (52719, 1), (52721, 2), (52726, 1), (52727, 1), (52733, 1), (52734, 1), (52735, 3), (52738, 2), (52739, 2), (52741, 3), (52742, 1), (52743, 1), (52751, 1), (52753, 2), (52757, 1), (52759, 1), (52762, 2), (52765, 1), (52766, 1), (52769, 2), (52771, 2), (52774, 1), (52777, 2), (52779, 2), (52781, 1), (52782, 1), (52783, 1), (52786, 2), (52787, 2), (52789, 1), (52790, 1), (52791, 1), (52795, 2), (52797, 1), (52798, 1), (52799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero264F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos264F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck264F

#print axioms MonskyCheck264F.sel_zero264F
#print axioms MonskyCheck264F.sel_pos264F
