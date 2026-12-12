/-
  bsd/MonskyCheck314F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 62601 ≤ n ≤ 62800, the lists of
  bsd/MonskyCheck314, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero314F   s₂(n) = 0 for every n in zeroList
    sel_pos314F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck314F
open MonskyCheck MonskyFast

def zeroList : List Nat := [62603, 62610, 62611, 62618, 62619, 62626, 62627, 62635, 62643, 62659, 62666, 62673, 62681, 62682, 62683, 62689, 62690, 62691, 62697, 62706, 62707, 62714, 62722, 62723, 62731, 62737, 62745, 62746, 62754, 62762, 62763, 62770, 62771, 62779, 62794]
def posList : List (Nat × Nat) := [(62601, 2), (62602, 2), (62605, 1), (62606, 3), (62607, 1), (62609, 2), (62614, 1), (62615, 1), (62617, 2), (62621, 1), (62623, 1), (62629, 1), (62630, 1), (62633, 2), (62634, 2), (62637, 1), (62638, 1), (62639, 1), (62641, 2), (62642, 2), (62645, 1), (62646, 1), (62647, 1), (62651, 2), (62653, 1), (62654, 1), (62655, 1), (62657, 2), (62661, 1), (62662, 1), (62663, 3), (62665, 2), (62669, 1), (62670, 3), (62674, 2), (62677, 3), (62679, 1), (62686, 1), (62687, 1), (62693, 1), (62695, 1), (62698, 2), (62701, 1), (62702, 1), (62705, 2), (62709, 1), (62710, 1), (62711, 1), (62715, 2), (62717, 1), (62718, 1), (62719, 1), (62726, 1), (62727, 3), (62729, 2), (62733, 1), (62734, 3), (62735, 1), (62738, 2), (62741, 1), (62742, 1), (62743, 1), (62747, 2), (62749, 1), (62751, 3), (62753, 2), (62755, 2), (62758, 1), (62759, 3), (62761, 2), (62765, 1), (62767, 1), (62773, 1), (62774, 1), (62777, 2), (62778, 2), (62781, 1), (62782, 1), (62783, 3), (62785, 2), (62786, 2), (62787, 2), (62789, 1), (62790, 1), (62791, 1), (62795, 2), (62797, 1), (62798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero314F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos314F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck314F

#print axioms MonskyCheck314F.sel_zero314F
#print axioms MonskyCheck314F.sel_pos314F
