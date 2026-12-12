/-
  bsd/MonskyCheck884F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 176601 ≤ n ≤ 176800, the lists of
  bsd/MonskyCheck884, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero884F   s₂(n) = 0 for every n in zeroList
    sel_pos884F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck884F
open MonskyCheck MonskyFast

def zeroList : List Nat := [176602, 176611, 176618, 176619, 176627, 176635, 176651, 176658, 176666, 176667, 176673, 176681, 176682, 176683, 176690, 176698, 176699, 176707, 176714, 176721, 176730, 176737, 176738, 176739, 176745, 176747, 176754, 176762, 176779, 176785, 176786, 176794]
def posList : List (Nat × Nat) := [(176603, 2), (176606, 1), (176609, 2), (176613, 1), (176614, 1), (176615, 1), (176617, 2), (176621, 1), (176622, 1), (176623, 1), (176626, 2), (176629, 1), (176630, 1), (176631, 1), (176633, 2), (176637, 3), (176638, 1), (176639, 1), (176641, 2), (176642, 2), (176646, 1), (176647, 3), (176649, 2), (176653, 3), (176654, 1), (176655, 1), (176657, 2), (176659, 2), (176662, 1), (176663, 1), (176665, 2), (176669, 3), (176671, 1), (176674, 2), (176677, 1), (176678, 1), (176685, 1), (176687, 1), (176689, 2), (176691, 2), (176693, 1), (176695, 1), (176701, 1), (176702, 1), (176703, 1), (176705, 2), (176709, 1), (176710, 3), (176711, 1), (176713, 2), (176717, 1), (176718, 1), (176719, 1), (176722, 2), (176723, 2), (176726, 1), (176727, 1), (176729, 2), (176731, 2), (176734, 1), (176735, 1), (176741, 1), (176746, 2), (176749, 1), (176753, 2), (176755, 2), (176757, 1), (176758, 1), (176759, 1), (176761, 2), (176763, 2), (176765, 1), (176766, 1), (176767, 3), (176770, 2), (176771, 2), (176773, 1), (176777, 2), (176782, 1), (176783, 1), (176789, 1), (176790, 1), (176791, 1), (176793, 2), (176795, 2), (176797, 1), (176798, 1), (176799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero884F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos884F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck884F

#print axioms MonskyCheck884F.sel_zero884F
#print axioms MonskyCheck884F.sel_pos884F
