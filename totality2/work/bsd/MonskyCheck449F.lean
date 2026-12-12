/-
  bsd/MonskyCheck449F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 89601 ≤ n ≤ 89800, the lists of
  bsd/MonskyCheck449, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero449F   s₂(n) = 0 for every n in zeroList
    sel_pos449F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck449F
open MonskyCheck MonskyFast

def zeroList : List Nat := [89601, 89603, 89611, 89617, 89619, 89626, 89627, 89634, 89642, 89651, 89659, 89666, 89673, 89682, 89691, 89715, 89722, 89723, 89731, 89737, 89738, 89762, 89763, 89770, 89771, 89778, 89779, 89786, 89794]
def posList : List (Nat × Nat) := [(89602, 2), (89605, 3), (89606, 3), (89607, 1), (89609, 4), (89610, 2), (89614, 1), (89615, 1), (89618, 2), (89623, 1), (89629, 1), (89630, 1), (89633, 2), (89635, 2), (89637, 1), (89638, 1), (89639, 1), (89641, 2), (89643, 2), (89645, 3), (89646, 1), (89647, 1), (89653, 1), (89654, 1), (89655, 1), (89657, 2), (89662, 3), (89663, 1), (89665, 2), (89669, 1), (89671, 1), (89674, 2), (89677, 1), (89678, 1), (89679, 1), (89681, 2), (89683, 2), (89686, 1), (89687, 1), (89689, 2), (89690, 2), (89693, 3), (89695, 1), (89697, 2), (89698, 2), (89699, 2), (89701, 1), (89702, 1), (89705, 2), (89706, 2), (89707, 2), (89709, 1), (89710, 1), (89711, 1), (89713, 2), (89714, 2), (89717, 3), (89718, 1), (89726, 1), (89727, 1), (89729, 2), (89733, 1), (89734, 1), (89735, 1), (89741, 1), (89742, 1), (89743, 3), (89745, 2), (89746, 2), (89747, 2), (89749, 1), (89751, 1), (89753, 2), (89754, 2), (89755, 2), (89758, 1), (89759, 1), (89761, 2), (89765, 3), (89767, 1), (89769, 2), (89773, 1), (89774, 1), (89777, 2), (89781, 1), (89783, 1), (89785, 2), (89789, 1), (89790, 1), (89791, 1), (89795, 2), (89797, 1), (89798, 3), (89799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero449F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos449F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck449F

#print axioms MonskyCheck449F.sel_zero449F
#print axioms MonskyCheck449F.sel_pos449F
