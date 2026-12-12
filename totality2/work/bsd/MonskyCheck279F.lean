/-
  bsd/MonskyCheck279F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 55601 ≤ n ≤ 55800, the lists of
  bsd/MonskyCheck279, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero279F   s₂(n) = 0 for every n in zeroList
    sel_pos279F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck279F
open MonskyCheck MonskyFast

def zeroList : List Nat := [55603, 55610, 55617, 55619, 55649, 55651, 55658, 55666, 55667, 55682, 55691, 55698, 55706, 55707, 55722, 55730, 55739, 55747, 55754, 55761, 55763, 55771, 55779, 55786, 55787]
def posList : List (Nat × Nat) := [(55605, 1), (55606, 1), (55607, 1), (55609, 2), (55613, 1), (55614, 3), (55618, 2), (55621, 1), (55622, 1), (55623, 1), (55626, 2), (55627, 2), (55630, 1), (55631, 1), (55633, 2), (55634, 2), (55635, 2), (55637, 3), (55639, 1), (55641, 2), (55642, 2), (55643, 2), (55645, 3), (55646, 1), (55653, 1), (55654, 1), (55655, 1), (55657, 2), (55659, 2), (55661, 1), (55662, 1), (55663, 1), (55669, 1), (55670, 1), (55671, 1), (55673, 2), (55677, 1), (55678, 1), (55679, 1), (55681, 2), (55685, 1), (55686, 1), (55687, 1), (55689, 2), (55690, 2), (55693, 1), (55694, 1), (55695, 1), (55697, 2), (55699, 2), (55702, 1), (55703, 1), (55705, 2), (55709, 1), (55711, 1), (55714, 2), (55715, 2), (55717, 1), (55718, 1), (55721, 2), (55723, 2), (55726, 1), (55727, 1), (55729, 2), (55731, 2), (55733, 1), (55734, 1), (55735, 3), (55741, 1), (55742, 1), (55743, 1), (55745, 2), (55749, 1), (55751, 1), (55753, 2), (55757, 3), (55758, 1), (55759, 3), (55765, 1), (55766, 1), (55767, 1), (55769, 2), (55774, 1), (55783, 1), (55785, 2), (55789, 1), (55790, 1), (55793, 2), (55794, 2), (55795, 2), (55797, 1), (55798, 1), (55799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero279F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos279F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck279F

#print axioms MonskyCheck279F.sel_zero279F
#print axioms MonskyCheck279F.sel_pos279F
