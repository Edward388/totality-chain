/-
  bsd/MonskyCheck644F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 128601 ≤ n ≤ 128800, the lists of
  bsd/MonskyCheck644, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero644F   s₂(n) = 0 for every n in zeroList
    sel_pos644F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck644F
open MonskyCheck MonskyFast

def zeroList : List Nat := [128602, 128603, 128618, 128627, 128633, 128634, 128642, 128649, 128658, 128659, 128666, 128667, 128683, 128689, 128690, 128697, 128698, 128706, 128707, 128714, 128722, 128730, 128738, 128746, 128747, 128762, 128769, 128771, 128787, 128794]
def posList : List (Nat × Nat) := [(128606, 1), (128607, 1), (128611, 2), (128613, 1), (128614, 1), (128615, 1), (128617, 4), (128621, 1), (128622, 1), (128626, 2), (128629, 1), (128630, 1), (128631, 1), (128635, 2), (128638, 1), (128639, 1), (128641, 2), (128643, 2), (128645, 1), (128647, 3), (128651, 2), (128653, 1), (128654, 1), (128657, 2), (128661, 1), (128662, 1), (128663, 1), (128665, 2), (128669, 1), (128670, 1), (128671, 3), (128677, 1), (128678, 1), (128679, 1), (128681, 2), (128685, 1), (128687, 1), (128693, 1), (128694, 1), (128695, 1), (128699, 2), (128701, 1), (128702, 1), (128703, 1), (128705, 2), (128710, 1), (128711, 1), (128713, 2), (128715, 2), (128717, 1), (128719, 3), (128721, 2), (128726, 1), (128729, 2), (128731, 2), (128733, 1), (128734, 1), (128735, 1), (128737, 2), (128739, 2), (128741, 3), (128742, 1), (128743, 1), (128749, 1), (128751, 1), (128753, 2), (128755, 2), (128757, 1), (128758, 1), (128759, 1), (128761, 2), (128765, 1), (128766, 1), (128767, 1), (128770, 2), (128773, 1), (128777, 2), (128779, 2), (128782, 1), (128783, 1), (128785, 2), (128786, 2), (128789, 3), (128791, 1), (128793, 2), (128795, 2), (128798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero644F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos644F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck644F

#print axioms MonskyCheck644F.sel_zero644F
#print axioms MonskyCheck644F.sel_pos644F
