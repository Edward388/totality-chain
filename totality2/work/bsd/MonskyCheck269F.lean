/-
  bsd/MonskyCheck269F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 53601 ≤ n ≤ 53800, the lists of
  bsd/MonskyCheck269, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero269F   s₂(n) = 0 for every n in zeroList
    sel_pos269F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck269F
open MonskyCheck MonskyFast

def zeroList : List Nat := [53610, 53611, 53626, 53627, 53642, 53651, 53659, 53673, 53682, 53699, 53705, 53707, 53713, 53714, 53715, 53722, 53731, 53738, 53745, 53746, 53747, 53755, 53763, 53769, 53778, 53786, 53794]
def posList : List (Nat × Nat) := [(53601, 2), (53602, 2), (53605, 3), (53607, 1), (53609, 2), (53614, 1), (53615, 1), (53617, 2), (53618, 2), (53619, 2), (53623, 1), (53629, 1), (53630, 1), (53633, 2), (53634, 2), (53635, 2), (53637, 1), (53638, 1), (53639, 1), (53641, 2), (53643, 2), (53645, 3), (53646, 1), (53647, 1), (53653, 1), (53654, 3), (53657, 2), (53661, 3), (53662, 3), (53663, 1), (53665, 2), (53666, 2), (53669, 3), (53670, 1), (53671, 3), (53674, 2), (53677, 1), (53678, 1), (53679, 1), (53681, 2), (53683, 2), (53686, 3), (53687, 1), (53689, 2), (53690, 2), (53691, 2), (53693, 1), (53695, 1), (53697, 2), (53698, 2), (53701, 1), (53702, 1), (53706, 2), (53709, 1), (53710, 3), (53711, 3), (53717, 1), (53718, 1), (53719, 1), (53723, 2), (53726, 1), (53727, 1), (53729, 2), (53733, 1), (53734, 1), (53735, 1), (53737, 2), (53741, 3), (53743, 3), (53749, 1), (53751, 1), (53758, 1), (53759, 1), (53761, 2), (53762, 2), (53765, 1), (53767, 3), (53770, 2), (53771, 2), (53773, 1), (53774, 1), (53777, 2), (53779, 2), (53781, 1), (53782, 1), (53783, 1), (53785, 2), (53787, 2), (53790, 1), (53791, 1), (53795, 2), (53797, 1), (53798, 1), (53799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero269F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos269F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck269F

#print axioms MonskyCheck269F.sel_zero269F
#print axioms MonskyCheck269F.sel_pos269F
