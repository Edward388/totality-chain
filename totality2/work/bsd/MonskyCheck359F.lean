/-
  bsd/MonskyCheck359F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 71601 ≤ n ≤ 71800, the lists of
  bsd/MonskyCheck359, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero359F   s₂(n) = 0 for every n in zeroList
    sel_pos359F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck359F
open MonskyCheck MonskyFast

def zeroList : List Nat := [71601, 71617, 71619, 71626, 71634, 71635, 71643, 71657, 71665, 71674, 71681, 71682, 71683, 71690, 71697, 71698, 71699, 71706, 71707, 71722, 71723, 71738, 71745, 71746, 71747, 71754, 71755, 71762, 71769, 71770, 71771, 71778, 71786, 71795]
def posList : List (Nat × Nat) := [(71602, 2), (71603, 2), (71605, 3), (71606, 1), (71607, 1), (71609, 2), (71610, 2), (71611, 2), (71614, 1), (71615, 1), (71618, 2), (71621, 1), (71623, 1), (71627, 2), (71629, 1), (71630, 1), (71633, 2), (71637, 1), (71639, 3), (71641, 2), (71642, 2), (71645, 3), (71646, 1), (71647, 1), (71651, 2), (71653, 1), (71654, 3), (71655, 1), (71659, 2), (71661, 1), (71662, 1), (71663, 1), (71666, 2), (71669, 1), (71670, 1), (71671, 1), (71673, 2), (71677, 1), (71678, 1), (71679, 1), (71686, 1), (71689, 4), (71691, 2), (71693, 1), (71695, 1), (71701, 1), (71702, 1), (71705, 2), (71709, 1), (71710, 1), (71711, 1), (71713, 2), (71714, 2), (71715, 2), (71717, 1), (71718, 3), (71719, 1), (71726, 1), (71727, 1), (71729, 2), (71731, 2), (71733, 1), (71734, 1), (71735, 1), (71737, 2), (71741, 1), (71742, 1), (71743, 3), (71749, 3), (71751, 1), (71758, 1), (71759, 1), (71761, 2), (71763, 2), (71765, 1), (71767, 1), (71773, 3), (71774, 1), (71777, 2), (71779, 2), (71781, 1), (71782, 1), (71783, 3), (71787, 2), (71789, 1), (71790, 1), (71791, 3), (71794, 2), (71797, 1), (71798, 1), (71799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero359F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos359F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck359F

#print axioms MonskyCheck359F.sel_zero359F
#print axioms MonskyCheck359F.sel_pos359F
