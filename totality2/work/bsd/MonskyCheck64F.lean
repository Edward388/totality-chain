/-
  bsd/MonskyCheck64F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 12601 ≤ n ≤ 12800, the lists of
  bsd/MonskyCheck64, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero64F   s₂(n) = 0 for every n in zeroList
    sel_pos64F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck64F
open MonskyCheck MonskyFast

def zeroList : List Nat := [12602, 12611, 12617, 12619, 12626, 12633, 12634, 12649, 12651, 12657, 12659, 12667, 12707, 12715, 12723, 12729, 12730, 12738, 12739, 12746, 12763, 12770, 12777, 12778, 12779, 12786, 12787, 12793, 12794, 12795]
def posList : List (Nat × Nat) := [(12601, 2), (12603, 2), (12605, 3), (12606, 1), (12607, 3), (12610, 2), (12613, 1), (12614, 1), (12621, 1), (12622, 1), (12623, 1), (12629, 3), (12630, 1), (12631, 1), (12637, 1), (12638, 3), (12639, 1), (12641, 2), (12643, 2), (12646, 1), (12647, 1), (12653, 1), (12655, 1), (12658, 2), (12661, 1), (12662, 1), (12665, 2), (12666, 2), (12669, 1), (12670, 1), (12671, 1), (12673, 2), (12674, 2), (12677, 1), (12678, 3), (12679, 1), (12682, 2), (12683, 2), (12685, 1), (12686, 1), (12687, 1), (12689, 2), (12693, 1), (12694, 3), (12695, 1), (12697, 2), (12698, 2), (12701, 1), (12702, 1), (12703, 1), (12706, 2), (12709, 1), (12710, 3), (12711, 1), (12713, 2), (12714, 2), (12718, 1), (12719, 3), (12721, 2), (12722, 2), (12727, 1), (12731, 2), (12733, 1), (12734, 1), (12737, 2), (12741, 1), (12742, 1), (12743, 1), (12745, 2), (12747, 2), (12749, 1), (12751, 1), (12754, 2), (12755, 2), (12757, 1), (12758, 1), (12759, 1), (12761, 2), (12765, 1), (12766, 1), (12767, 1), (12773, 3), (12774, 1), (12781, 1), (12782, 1), (12783, 1), (12785, 2), (12790, 1), (12791, 1), (12797, 1), (12799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero64F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos64F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck64F

#print axioms MonskyCheck64F.sel_zero64F
#print axioms MonskyCheck64F.sel_pos64F
