/-
  bsd/MonskyCheck89F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 17601 ≤ n ≤ 17800, the lists of
  bsd/MonskyCheck89, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero89F   s₂(n) = 0 for every n in zeroList
    sel_pos89F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck89F
open MonskyCheck MonskyFast

def zeroList : List Nat := [17601, 17602, 17603, 17610, 17611, 17626, 17627, 17633, 17634, 17635, 17642, 17659, 17674, 17682, 17683, 17690, 17691, 17706, 17707, 17715, 17722, 17723, 17746, 17747, 17755, 17762, 17763, 17769, 17770, 17771, 17778, 17779, 17786]
def posList : List (Nat × Nat) := [(17605, 1), (17606, 1), (17607, 1), (17609, 2), (17614, 1), (17615, 1), (17617, 2), (17618, 2), (17619, 2), (17621, 1), (17623, 1), (17630, 3), (17637, 1), (17638, 1), (17639, 1), (17641, 2), (17643, 2), (17645, 3), (17646, 1), (17647, 3), (17651, 2), (17653, 1), (17654, 1), (17655, 1), (17657, 2), (17662, 1), (17663, 3), (17665, 2), (17669, 1), (17670, 1), (17671, 3), (17673, 2), (17677, 1), (17678, 1), (17679, 1), (17681, 2), (17686, 1), (17687, 1), (17693, 3), (17695, 1), (17697, 2), (17698, 2), (17699, 2), (17701, 1), (17702, 1), (17705, 2), (17709, 1), (17710, 1), (17711, 3), (17713, 2), (17714, 2), (17717, 1), (17718, 3), (17719, 1), (17726, 1), (17727, 1), (17729, 2), (17731, 2), (17733, 1), (17734, 1), (17735, 1), (17737, 2), (17741, 3), (17742, 1), (17743, 1), (17749, 1), (17751, 3), (17753, 4), (17754, 2), (17758, 1), (17759, 1), (17761, 2), (17765, 1), (17767, 1), (17773, 1), (17774, 1), (17777, 2), (17781, 1), (17782, 3), (17783, 1), (17785, 2), (17789, 1), (17790, 1), (17791, 1), (17794, 2), (17795, 2), (17798, 1), (17799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero89F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos89F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck89F

#print axioms MonskyCheck89F.sel_zero89F
#print axioms MonskyCheck89F.sel_pos89F
