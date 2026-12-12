/-
  bsd/MonskyCheck454F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 90601 ≤ n ≤ 90800, the lists of
  bsd/MonskyCheck454, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero454F   s₂(n) = 0 for every n in zeroList
    sel_pos454F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck454F
open MonskyCheck MonskyFast

def zeroList : List Nat := [90609, 90610, 90619, 90633, 90634, 90635, 90642, 90651, 90659, 90667, 90673, 90682, 90690, 90705, 90707, 90714, 90715, 90731, 90739, 90755, 90762, 90770, 90771, 90777, 90778, 90779, 90786, 90787, 90795]
def posList : List (Nat × Nat) := [(90602, 2), (90605, 3), (90606, 1), (90607, 1), (90613, 1), (90614, 1), (90615, 1), (90617, 2), (90618, 2), (90622, 1), (90623, 1), (90626, 4), (90627, 2), (90631, 1), (90637, 1), (90638, 1), (90641, 2), (90643, 2), (90645, 1), (90646, 1), (90647, 1), (90649, 2), (90653, 1), (90654, 1), (90655, 1), (90658, 2), (90661, 1), (90662, 1), (90663, 1), (90665, 2), (90669, 1), (90670, 1), (90671, 1), (90674, 2), (90677, 1), (90678, 1), (90679, 1), (90681, 2), (90683, 2), (90685, 1), (90686, 1), (90687, 1), (90689, 2), (90691, 2), (90694, 1), (90695, 1), (90697, 2), (90698, 2), (90701, 3), (90703, 1), (90706, 2), (90709, 1), (90710, 1), (90713, 2), (90717, 1), (90718, 1), (90719, 1), (90721, 2), (90722, 2), (90723, 2), (90726, 3), (90727, 1), (90730, 2), (90733, 3), (90734, 1), (90735, 1), (90737, 2), (90741, 1), (90742, 1), (90743, 1), (90745, 2), (90749, 1), (90751, 3), (90754, 2), (90757, 1), (90758, 1), (90759, 1), (90761, 2), (90763, 2), (90766, 1), (90767, 1), (90769, 2), (90773, 1), (90781, 1), (90782, 1), (90785, 2), (90789, 1), (90790, 1), (90791, 1), (90793, 2), (90794, 2), (90798, 1), (90799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero454F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos454F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck454F

#print axioms MonskyCheck454F.sel_zero454F
#print axioms MonskyCheck454F.sel_pos454F
