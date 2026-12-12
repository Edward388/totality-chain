/-
  bsd/MonskyCheck74F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 14601 ≤ n ≤ 14800, the lists of
  bsd/MonskyCheck74, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero74F   s₂(n) = 0 for every n in zeroList
    sel_pos74F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck74F
open MonskyCheck MonskyFast

def zeroList : List Nat := [14618, 14619, 14627, 14635, 14665, 14666, 14667, 14674, 14683, 14690, 14691, 14698, 14699, 14723, 14731, 14745, 14746, 14747, 14754, 14755, 14770, 14771, 14779, 14793]
def posList : List (Nat × Nat) := [(14601, 2), (14603, 2), (14605, 1), (14606, 1), (14609, 2), (14610, 2), (14611, 2), (14613, 1), (14614, 1), (14615, 1), (14617, 2), (14621, 1), (14622, 1), (14623, 1), (14626, 2), (14629, 1), (14630, 1), (14631, 1), (14633, 2), (14637, 3), (14638, 1), (14639, 1), (14642, 2), (14645, 3), (14646, 1), (14647, 3), (14649, 2), (14653, 1), (14654, 1), (14655, 1), (14657, 2), (14658, 2), (14659, 2), (14662, 1), (14663, 1), (14669, 1), (14671, 3), (14673, 2), (14677, 1), (14678, 1), (14681, 2), (14682, 2), (14685, 1), (14686, 1), (14687, 1), (14689, 2), (14693, 1), (14694, 1), (14695, 1), (14701, 3), (14702, 1), (14705, 2), (14707, 2), (14709, 1), (14710, 1), (14711, 1), (14713, 2), (14714, 2), (14717, 1), (14718, 1), (14719, 3), (14721, 2), (14722, 4), (14726, 1), (14727, 1), (14729, 2), (14730, 2), (14734, 1), (14735, 1), (14737, 2), (14738, 2), (14741, 1), (14743, 1), (14753, 2), (14757, 1), (14758, 1), (14759, 1), (14761, 2), (14763, 2), (14765, 1), (14766, 1), (14767, 1), (14773, 1), (14774, 1), (14777, 2), (14781, 1), (14782, 1), (14783, 1), (14785, 2), (14786, 2), (14789, 1), (14790, 1), (14791, 1), (14794, 2), (14795, 2), (14797, 1), (14799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero74F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos74F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck74F

#print axioms MonskyCheck74F.sel_zero74F
#print axioms MonskyCheck74F.sel_pos74F
