/-
  bsd/MonskyCheck254F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 50601 ≤ n ≤ 50800, the lists of
  bsd/MonskyCheck254, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero254F   s₂(n) = 0 for every n in zeroList
    sel_pos254F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck254F
open MonskyCheck MonskyFast

def zeroList : List Nat := [50601, 50602, 50603, 50611, 50618, 50627, 50633, 50635, 50649, 50651, 50657, 50658, 50659, 50667, 50673, 50674, 50681, 50683, 50690, 50698, 50707, 50713, 50714, 50721, 50723, 50730, 50731, 50745, 50746, 50754, 50762, 50770, 50785, 50786, 50793]
def posList : List (Nat × Nat) := [(50605, 3), (50606, 1), (50609, 4), (50610, 2), (50613, 1), (50614, 1), (50615, 1), (50619, 2), (50621, 1), (50622, 1), (50623, 3), (50626, 2), (50629, 3), (50630, 1), (50631, 1), (50637, 1), (50638, 1), (50639, 3), (50641, 2), (50642, 2), (50645, 1), (50646, 1), (50647, 1), (50654, 1), (50655, 1), (50662, 3), (50663, 1), (50665, 2), (50669, 1), (50671, 1), (50677, 1), (50678, 1), (50682, 2), (50685, 3), (50686, 1), (50687, 1), (50689, 2), (50691, 2), (50693, 1), (50694, 1), (50695, 1), (50701, 1), (50702, 1), (50703, 1), (50705, 2), (50709, 1), (50710, 1), (50711, 3), (50717, 1), (50718, 1), (50719, 1), (50722, 2), (50726, 1), (50727, 1), (50729, 2), (50734, 1), (50735, 1), (50737, 2), (50738, 2), (50739, 2), (50741, 1), (50743, 1), (50747, 2), (50749, 1), (50753, 2), (50755, 2), (50757, 1), (50758, 3), (50759, 1), (50761, 2), (50763, 2), (50765, 1), (50766, 1), (50767, 1), (50771, 2), (50773, 1), (50774, 1), (50777, 2), (50779, 2), (50781, 1), (50782, 1), (50783, 1), (50789, 1), (50790, 1), (50791, 1), (50794, 2), (50795, 2), (50797, 1), (50798, 1), (50799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero254F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos254F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck254F

#print axioms MonskyCheck254F.sel_zero254F
#print axioms MonskyCheck254F.sel_pos254F
