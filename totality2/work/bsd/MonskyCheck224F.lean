/-
  bsd/MonskyCheck224F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 44601 ≤ n ≤ 44800, the lists of
  bsd/MonskyCheck224, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero224F   s₂(n) = 0 for every n in zeroList
    sel_pos224F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck224F
open MonskyCheck MonskyFast

def zeroList : List Nat := [44601, 44602, 44603, 44610, 44611, 44626, 44634, 44635, 44651, 44659, 44666, 44673, 44681, 44682, 44683, 44690, 44691, 44697, 44698, 44699, 44706, 44707, 44715, 44722, 44723, 44745, 44746, 44754, 44762, 44763, 44769, 44771, 44778, 44779, 44794]
def posList : List (Nat × Nat) := [(44605, 1), (44606, 1), (44607, 1), (44609, 2), (44614, 1), (44615, 1), (44617, 2), (44618, 2), (44619, 2), (44621, 1), (44623, 1), (44627, 2), (44629, 3), (44630, 1), (44633, 2), (44637, 1), (44638, 1), (44641, 2), (44642, 2), (44643, 2), (44645, 3), (44646, 1), (44647, 1), (44653, 1), (44654, 1), (44655, 1), (44657, 2), (44661, 1), (44662, 1), (44663, 1), (44665, 2), (44669, 1), (44670, 3), (44671, 1), (44674, 2), (44677, 1), (44678, 3), (44679, 1), (44686, 1), (44687, 1), (44689, 2), (44693, 1), (44695, 1), (44701, 1), (44702, 3), (44705, 2), (44709, 1), (44710, 1), (44711, 1), (44713, 2), (44714, 2), (44717, 3), (44718, 1), (44719, 1), (44726, 1), (44727, 1), (44729, 2), (44731, 2), (44733, 1), (44734, 1), (44735, 1), (44738, 2), (44741, 1), (44742, 1), (44743, 1), (44747, 2), (44749, 1), (44751, 1), (44753, 2), (44755, 2), (44758, 1), (44759, 3), (44761, 4), (44765, 1), (44767, 1), (44773, 1), (44774, 1), (44777, 2), (44781, 1), (44782, 1), (44783, 1), (44787, 2), (44789, 1), (44790, 1), (44791, 1), (44797, 1), (44798, 1), (44799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero224F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos224F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck224F

#print axioms MonskyCheck224F.sel_zero224F
#print axioms MonskyCheck224F.sel_pos224F
