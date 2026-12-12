/-
  bsd/MonskyCheck339F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 67601 ≤ n ≤ 67800, the lists of
  bsd/MonskyCheck339, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero339F   s₂(n) = 0 for every n in zeroList
    sel_pos339F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck339F
open MonskyCheck MonskyFast

def zeroList : List Nat := [67602, 67619, 67642, 67643, 67651, 67658, 67673, 67682, 67697, 67699, 67706, 67713, 67715, 67722, 67723, 67737, 67739, 67747, 67754, 67755, 67763, 67771, 67786, 67793, 67794, 67795]
def posList : List (Nat × Nat) := [(67601, 2), (67603, 2), (67605, 1), (67606, 3), (67607, 1), (67609, 2), (67610, 2), (67611, 2), (67613, 1), (67614, 1), (67615, 1), (67618, 2), (67621, 1), (67622, 1), (67623, 1), (67627, 2), (67629, 1), (67630, 1), (67631, 1), (67633, 2), (67634, 2), (67637, 1), (67638, 1), (67641, 2), (67645, 1), (67646, 1), (67647, 1), (67649, 2), (67654, 1), (67655, 1), (67657, 2), (67659, 2), (67661, 1), (67663, 3), (67665, 2), (67666, 2), (67667, 2), (67670, 1), (67674, 2), (67677, 1), (67678, 1), (67679, 1), (67681, 2), (67683, 2), (67685, 1), (67686, 1), (67687, 1), (67690, 2), (67691, 2), (67693, 1), (67694, 1), (67695, 1), (67701, 1), (67702, 1), (67703, 3), (67705, 2), (67709, 1), (67710, 1), (67711, 3), (67714, 2), (67717, 3), (67719, 1), (67721, 4), (67726, 1), (67727, 1), (67729, 4), (67730, 2), (67731, 2), (67733, 1), (67735, 1), (67738, 2), (67741, 1), (67742, 1), (67745, 2), (67746, 2), (67749, 1), (67751, 1), (67753, 2), (67757, 1), (67758, 1), (67759, 1), (67762, 4), (67765, 1), (67766, 1), (67773, 1), (67774, 3), (67777, 2), (67778, 2), (67781, 1), (67782, 1), (67783, 1), (67785, 2), (67787, 2), (67789, 1), (67790, 1), (67791, 1), (67798, 1), (67799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero339F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos339F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck339F

#print axioms MonskyCheck339F.sel_zero339F
#print axioms MonskyCheck339F.sel_pos339F
