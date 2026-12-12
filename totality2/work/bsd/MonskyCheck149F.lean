/-
  bsd/MonskyCheck149F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 29601 ≤ n ≤ 29800, the lists of
  bsd/MonskyCheck149, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero149F   s₂(n) = 0 for every n in zeroList
    sel_pos149F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck149F
open MonskyCheck MonskyFast

def zeroList : List Nat := [29611, 29618, 29626, 29634, 29635, 29642, 29649, 29651, 29666, 29667, 29674, 29681, 29683, 29689, 29706, 29713, 29714, 29715, 29721, 29723, 29730, 29737, 29738, 29746, 29747, 29769, 29777, 29778, 29785, 29787, 29793]
def posList : List (Nat × Nat) := [(29603, 2), (29605, 3), (29606, 3), (29607, 1), (29609, 2), (29613, 1), (29614, 3), (29615, 1), (29617, 2), (29621, 1), (29622, 1), (29623, 1), (29627, 2), (29629, 1), (29630, 1), (29631, 1), (29633, 2), (29638, 1), (29639, 1), (29641, 2), (29643, 2), (29647, 3), (29653, 1), (29654, 1), (29657, 2), (29658, 2), (29659, 2), (29661, 1), (29662, 1), (29663, 1), (29665, 2), (29669, 1), (29670, 1), (29671, 1), (29677, 1), (29678, 1), (29679, 1), (29685, 1), (29686, 1), (29687, 1), (29690, 2), (29693, 1), (29695, 1), (29697, 2), (29698, 2), (29699, 2), (29701, 1), (29702, 1), (29703, 1), (29705, 2), (29707, 2), (29710, 1), (29711, 1), (29717, 1), (29719, 1), (29722, 2), (29726, 3), (29729, 2), (29731, 2), (29733, 1), (29734, 1), (29735, 1), (29739, 2), (29741, 1), (29742, 1), (29749, 1), (29751, 1), (29753, 2), (29755, 2), (29757, 1), (29758, 1), (29759, 1), (29761, 2), (29762, 2), (29765, 1), (29770, 2), (29771, 2), (29773, 1), (29774, 1), (29779, 2), (29782, 1), (29783, 1), (29786, 2), (29789, 1), (29794, 2), (29795, 2), (29797, 1), (29798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero149F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos149F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck149F

#print axioms MonskyCheck149F.sel_zero149F
#print axioms MonskyCheck149F.sel_pos149F
