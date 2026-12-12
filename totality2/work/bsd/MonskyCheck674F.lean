/-
  bsd/MonskyCheck674F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 134601 ≤ n ≤ 134800, the lists of
  bsd/MonskyCheck674, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero674F   s₂(n) = 0 for every n in zeroList
    sel_pos674F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck674F
open MonskyCheck MonskyFast

def zeroList : List Nat := [134601, 134618, 134619, 134626, 134627, 134634, 134635, 134665, 134682, 134683, 134690, 134691, 134697, 134698, 134699, 134706, 134707, 134713, 134714, 134729, 134731, 134737, 134747, 134761, 134763, 134769, 134770, 134778, 134785, 134786, 134787]
def posList : List (Nat × Nat) := [(134602, 2), (134605, 3), (134606, 1), (134607, 1), (134609, 2), (134610, 2), (134611, 2), (134614, 1), (134615, 1), (134617, 2), (134621, 1), (134623, 1), (134629, 1), (134630, 1), (134633, 2), (134637, 1), (134638, 1), (134639, 1), (134641, 2), (134642, 2), (134643, 2), (134645, 1), (134646, 3), (134647, 1), (134651, 2), (134654, 1), (134655, 1), (134659, 2), (134661, 1), (134662, 3), (134663, 1), (134666, 2), (134669, 1), (134671, 1), (134677, 1), (134678, 1), (134679, 1), (134681, 2), (134686, 1), (134687, 1), (134695, 3), (134702, 1), (134705, 4), (134709, 1), (134710, 1), (134711, 1), (134715, 2), (134717, 1), (134718, 1), (134719, 1), (134722, 2), (134723, 2), (134726, 1), (134727, 1), (134733, 3), (134734, 1), (134735, 1), (134738, 2), (134741, 1), (134742, 1), (134743, 1), (134745, 2), (134746, 2), (134751, 1), (134753, 2), (134754, 2), (134755, 2), (134758, 1), (134759, 1), (134762, 2), (134765, 1), (134767, 1), (134771, 2), (134773, 1), (134774, 1), (134777, 2), (134779, 2), (134781, 1), (134782, 1), (134783, 1), (134789, 1), (134790, 1), (134791, 1), (134795, 2), (134797, 1), (134798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero674F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos674F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck674F

#print axioms MonskyCheck674F.sel_zero674F
#print axioms MonskyCheck674F.sel_pos674F
