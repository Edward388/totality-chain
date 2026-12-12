/-
  bsd/MonskyCheck99F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 19601 ≤ n ≤ 19800, the lists of
  bsd/MonskyCheck99, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero99F   s₂(n) = 0 for every n in zeroList
    sel_pos99F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck99F
open MonskyCheck MonskyFast

def zeroList : List Nat := [19603, 19626, 19635, 19641, 19651, 19657, 19658, 19682, 19689, 19690, 19691, 19699, 19705, 19706, 19707, 19713, 19715, 19722, 19730, 19738, 19739, 19754, 19761, 19763, 19771, 19786, 19787, 19794, 19795]
def posList : List (Nat × Nat) := [(19601, 2), (19605, 1), (19606, 1), (19607, 3), (19609, 2), (19610, 2), (19613, 1), (19614, 1), (19615, 1), (19617, 2), (19618, 4), (19619, 2), (19621, 1), (19622, 1), (19623, 1), (19627, 2), (19630, 1), (19631, 1), (19633, 2), (19634, 2), (19637, 3), (19639, 1), (19642, 2), (19643, 2), (19645, 3), (19646, 1), (19653, 1), (19654, 1), (19655, 1), (19659, 2), (19661, 1), (19662, 1), (19666, 2), (19667, 2), (19669, 3), (19670, 3), (19671, 1), (19673, 2), (19677, 1), (19678, 1), (19679, 1), (19681, 2), (19685, 1), (19686, 1), (19687, 1), (19693, 1), (19694, 1), (19695, 1), (19697, 2), (19702, 1), (19703, 1), (19709, 1), (19711, 3), (19714, 2), (19717, 1), (19718, 1), (19721, 2), (19726, 3), (19727, 1), (19729, 2), (19731, 2), (19733, 1), (19734, 1), (19735, 1), (19741, 1), (19742, 1), (19743, 1), (19745, 2), (19749, 1), (19751, 1), (19753, 2), (19757, 1), (19758, 1), (19759, 1), (19762, 4), (19765, 1), (19766, 1), (19767, 1), (19769, 2), (19770, 2), (19774, 1), (19777, 2), (19778, 2), (19779, 2), (19781, 1), (19783, 1), (19785, 2), (19789, 1), (19790, 1), (19793, 2), (19797, 1), (19798, 1), (19799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero99F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos99F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck99F

#print axioms MonskyCheck99F.sel_zero99F
#print axioms MonskyCheck99F.sel_pos99F
