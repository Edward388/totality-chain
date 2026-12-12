/-
  bsd/MonskyCheck829F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 165601 ≤ n ≤ 165800, the lists of
  bsd/MonskyCheck829, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero829F   s₂(n) = 0 for every n in zeroList
    sel_pos829F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck829F
open MonskyCheck MonskyFast

def zeroList : List Nat := [165611, 165619, 165626, 165635, 165642, 165643, 165651, 165657, 165658, 165666, 165667, 165674, 165682, 165691, 165698, 165705, 165706, 165707, 165714, 165722, 165723, 165729, 165730, 165737, 165739, 165763, 165777, 165779, 165786, 165787, 165794, 165795]
def posList : List (Nat × Nat) := [(165601, 2), (165602, 2), (165603, 2), (165605, 1), (165606, 1), (165607, 1), (165610, 2), (165613, 1), (165614, 3), (165615, 3), (165617, 2), (165621, 1), (165622, 1), (165623, 1), (165629, 3), (165630, 3), (165631, 3), (165633, 2), (165634, 2), (165637, 3), (165638, 3), (165639, 1), (165641, 2), (165646, 1), (165647, 3), (165653, 1), (165655, 1), (165659, 2), (165661, 1), (165662, 1), (165665, 2), (165670, 1), (165671, 1), (165673, 2), (165678, 1), (165679, 1), (165683, 2), (165685, 3), (165686, 1), (165687, 1), (165689, 2), (165693, 1), (165694, 1), (165695, 1), (165697, 2), (165701, 1), (165702, 1), (165703, 1), (165709, 1), (165710, 1), (165711, 1), (165713, 2), (165715, 2), (165719, 1), (165721, 2), (165727, 3), (165733, 3), (165734, 1), (165738, 2), (165741, 1), (165742, 3), (165743, 1), (165745, 2), (165746, 2), (165747, 2), (165749, 1), (165751, 1), (165754, 2), (165755, 2), (165757, 1), (165758, 1), (165759, 1), (165761, 2), (165765, 1), (165766, 1), (165769, 2), (165773, 1), (165774, 1), (165778, 2), (165781, 1), (165782, 1), (165783, 3), (165785, 2), (165790, 3), (165791, 1), (165793, 2), (165797, 3), (165799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero829F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos829F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck829F

#print axioms MonskyCheck829F.sel_zero829F
#print axioms MonskyCheck829F.sel_pos829F
