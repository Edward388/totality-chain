/-
  bsd/MonskyCheck749F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 149601 ≤ n ≤ 149800, the lists of
  bsd/MonskyCheck749, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero749F   s₂(n) = 0 for every n in zeroList
    sel_pos749F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck749F
open MonskyCheck MonskyFast

def zeroList : List Nat := [149602, 149603, 149610, 149619, 149626, 149627, 149633, 149635, 149642, 149649, 149651, 149658, 149659, 149666, 149667, 149673, 149691, 149699, 149721, 149722, 149723, 149730, 149731, 149738, 149745, 149754, 149770, 149771, 149777, 149779, 149786]
def posList : List (Nat × Nat) := [(149601, 2), (149605, 3), (149606, 3), (149611, 2), (149613, 1), (149614, 1), (149615, 1), (149617, 2), (149618, 2), (149621, 3), (149622, 1), (149623, 1), (149629, 1), (149630, 1), (149631, 1), (149637, 3), (149638, 1), (149639, 1), (149641, 2), (149647, 3), (149653, 1), (149654, 1), (149655, 1), (149657, 2), (149662, 1), (149663, 1), (149665, 2), (149669, 3), (149671, 3), (149674, 2), (149678, 1), (149681, 2), (149682, 2), (149685, 1), (149686, 1), (149687, 1), (149689, 2), (149690, 2), (149693, 1), (149694, 1), (149701, 1), (149703, 1), (149705, 2), (149709, 1), (149710, 1), (149711, 1), (149713, 2), (149714, 2), (149717, 1), (149718, 1), (149719, 3), (149726, 1), (149727, 1), (149729, 2), (149735, 1), (149737, 2), (149739, 2), (149741, 1), (149743, 1), (149746, 2), (149747, 2), (149749, 1), (149753, 2), (149755, 2), (149757, 1), (149758, 1), (149759, 1), (149761, 2), (149762, 2), (149763, 2), (149765, 1), (149766, 1), (149767, 1), (149773, 1), (149774, 1), (149781, 1), (149782, 1), (149783, 1), (149785, 2), (149789, 1), (149790, 1), (149791, 1), (149794, 2), (149795, 2), (149797, 1), (149799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero749F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos749F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck749F

#print axioms MonskyCheck749F.sel_zero749F
#print axioms MonskyCheck749F.sel_pos749F
