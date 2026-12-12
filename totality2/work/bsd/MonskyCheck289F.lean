/-
  bsd/MonskyCheck289F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 57601 ≤ n ≤ 57800, the lists of
  bsd/MonskyCheck289, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero289F   s₂(n) = 0 for every n in zeroList
    sel_pos289F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck289F
open MonskyCheck MonskyFast

def zeroList : List Nat := [57602, 57603, 57611, 57619, 57626, 57633, 57635, 57643, 57651, 57657, 57659, 57665, 57666, 57667, 57674, 57683, 57705, 57706, 57714, 57729, 57731, 57746, 57754, 57761, 57777, 57785, 57786, 57787, 57794, 57795]
def posList : List (Nat × Nat) := [(57601, 2), (57605, 3), (57606, 3), (57607, 1), (57610, 2), (57613, 1), (57614, 1), (57615, 1), (57617, 2), (57621, 1), (57622, 1), (57623, 1), (57630, 3), (57631, 3), (57634, 2), (57637, 1), (57638, 3), (57639, 1), (57641, 2), (57642, 2), (57646, 1), (57647, 3), (57649, 2), (57653, 1), (57655, 1), (57658, 2), (57662, 1), (57669, 1), (57670, 1), (57671, 1), (57677, 1), (57678, 1), (57679, 1), (57682, 2), (57685, 1), (57686, 1), (57687, 1), (57689, 2), (57691, 2), (57693, 1), (57694, 1), (57695, 3), (57697, 2), (57698, 2), (57701, 1), (57702, 1), (57703, 1), (57707, 2), (57709, 1), (57710, 1), (57711, 1), (57713, 2), (57715, 4), (57718, 1), (57719, 1), (57721, 2), (57723, 2), (57727, 1), (57730, 2), (57733, 1), (57734, 1), (57737, 2), (57738, 2), (57739, 2), (57741, 1), (57742, 1), (57743, 1), (57745, 2), (57747, 2), (57749, 1), (57751, 1), (57755, 2), (57757, 3), (57758, 1), (57759, 1), (57763, 2), (57765, 1), (57766, 3), (57767, 1), (57769, 2), (57770, 2), (57773, 1), (57774, 1), (57778, 2), (57779, 2), (57781, 1), (57782, 1), (57783, 3), (57790, 1), (57791, 1), (57793, 2), (57797, 1), (57799, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero289F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos289F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck289F

#print axioms MonskyCheck289F.sel_zero289F
#print axioms MonskyCheck289F.sel_pos289F
