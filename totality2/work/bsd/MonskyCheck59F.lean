/-
  bsd/MonskyCheck59F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 11601 ≤ n ≤ 11800, the lists of
  bsd/MonskyCheck59, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero59F   s₂(n) = 0 for every n in zeroList
    sel_pos59F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck59F
open MonskyCheck MonskyFast

def zeroList : List Nat := [11609, 11611, 11618, 11626, 11634, 11642, 11643, 11649, 11651, 11658, 11666, 11674, 11683, 11699, 11706, 11721, 11722, 11730, 11731, 11738, 11739, 11747, 11761, 11769, 11770, 11771, 11779, 11787, 11793, 11795]
def posList : List (Nat × Nat) := [(11602, 2), (11603, 2), (11605, 1), (11606, 1), (11607, 1), (11614, 1), (11615, 1), (11617, 2), (11621, 1), (11622, 1), (11623, 1), (11627, 2), (11629, 3), (11630, 1), (11631, 1), (11633, 2), (11635, 2), (11639, 1), (11641, 2), (11645, 1), (11647, 1), (11653, 1), (11654, 1), (11657, 2), (11659, 2), (11663, 1), (11665, 2), (11667, 2), (11669, 1), (11670, 1), (11671, 1), (11677, 1), (11678, 1), (11679, 1), (11681, 2), (11685, 1), (11686, 1), (11687, 1), (11689, 2), (11690, 2), (11693, 1), (11694, 1), (11695, 1), (11697, 2), (11698, 2), (11701, 1), (11702, 1), (11703, 1), (11705, 2), (11707, 2), (11710, 1), (11713, 4), (11714, 2), (11715, 2), (11717, 1), (11719, 1), (11723, 2), (11726, 1), (11729, 2), (11733, 1), (11734, 1), (11735, 1), (11741, 1), (11742, 1), (11743, 1), (11746, 2), (11749, 1), (11751, 1), (11753, 2), (11755, 2), (11757, 1), (11758, 1), (11759, 1), (11762, 2), (11765, 3), (11766, 1), (11773, 1), (11777, 2), (11778, 2), (11782, 1), (11783, 1), (11785, 2), (11786, 2), (11789, 1), (11791, 1), (11794, 2), (11797, 1), (11798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero59F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos59F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck59F

#print axioms MonskyCheck59F.sel_zero59F
#print axioms MonskyCheck59F.sel_pos59F
