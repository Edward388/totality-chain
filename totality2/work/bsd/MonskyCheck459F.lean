/-
  bsd/MonskyCheck459F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 91601 ≤ n ≤ 91800, the lists of
  bsd/MonskyCheck459, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero459F   s₂(n) = 0 for every n in zeroList
    sel_pos459F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck459F
open MonskyCheck MonskyFast

def zeroList : List Nat := [91601, 91603, 91617, 91618, 91619, 91626, 91633, 91635, 91641, 91642, 91643, 91651, 91667, 91689, 91691, 91706, 91713, 91715, 91729, 91730, 91738, 91747, 91754, 91763, 91769, 91770, 91771, 91778, 91779, 91785, 91786, 91794]
def posList : List (Nat × Nat) := [(91605, 1), (91606, 3), (91607, 1), (91609, 2), (91610, 2), (91614, 1), (91615, 1), (91621, 1), (91622, 1), (91623, 1), (91627, 2), (91631, 1), (91634, 2), (91637, 1), (91639, 1), (91645, 3), (91646, 1), (91649, 2), (91653, 1), (91654, 1), (91655, 1), (91657, 2), (91658, 2), (91659, 2), (91661, 1), (91662, 1), (91663, 3), (91666, 2), (91670, 1), (91671, 1), (91673, 2), (91677, 1), (91678, 1), (91681, 4), (91682, 2), (91685, 1), (91686, 1), (91687, 1), (91690, 2), (91693, 1), (91695, 1), (91697, 2), (91698, 2), (91699, 2), (91702, 1), (91703, 1), (91705, 2), (91707, 2), (91709, 1), (91711, 1), (91714, 2), (91717, 3), (91721, 2), (91722, 2), (91726, 1), (91727, 1), (91731, 2), (91733, 1), (91734, 3), (91735, 1), (91739, 2), (91741, 1), (91742, 3), (91743, 3), (91745, 2), (91749, 3), (91751, 1), (91753, 2), (91757, 1), (91758, 1), (91759, 1), (91761, 2), (91762, 2), (91765, 1), (91766, 3), (91774, 1), (91781, 1), (91783, 1), (91787, 2), (91789, 1), (91790, 1), (91793, 2), (91795, 2), (91797, 1), (91798, 1), (91799, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero459F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos459F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck459F

#print axioms MonskyCheck459F.sel_zero459F
#print axioms MonskyCheck459F.sel_pos459F
