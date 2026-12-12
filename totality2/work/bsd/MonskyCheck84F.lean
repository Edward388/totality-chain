/-
  bsd/MonskyCheck84F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 16601 ≤ n ≤ 16800, the lists of
  bsd/MonskyCheck84, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero84F   s₂(n) = 0 for every n in zeroList
    sel_pos84F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck84F
open MonskyCheck MonskyFast

def zeroList : List Nat := [16602, 16603, 16617, 16619, 16627, 16634, 16635, 16642, 16651, 16665, 16689, 16690, 16691, 16697, 16699, 16715, 16730, 16737, 16746, 16747, 16753, 16755, 16763, 16770, 16777, 16778, 16787]
def posList : List (Nat × Nat) := [(16601, 2), (16607, 1), (16609, 4), (16610, 2), (16613, 1), (16615, 1), (16618, 2), (16621, 1), (16622, 1), (16626, 2), (16629, 1), (16630, 1), (16631, 1), (16633, 2), (16637, 1), (16638, 1), (16639, 3), (16643, 2), (16645, 3), (16646, 1), (16647, 1), (16649, 2), (16653, 1), (16654, 1), (16655, 1), (16657, 2), (16658, 2), (16661, 1), (16662, 1), (16663, 1), (16666, 2), (16667, 2), (16669, 1), (16670, 1), (16671, 1), (16673, 2), (16674, 2), (16678, 1), (16679, 1), (16681, 2), (16682, 2), (16683, 2), (16685, 1), (16687, 1), (16693, 1), (16694, 3), (16701, 1), (16702, 1), (16703, 1), (16705, 2), (16706, 2), (16707, 2), (16710, 1), (16711, 1), (16714, 2), (16717, 1), (16718, 1), (16719, 1), (16721, 2), (16723, 2), (16726, 1), (16727, 1), (16729, 2), (16733, 1), (16734, 1), (16735, 1), (16738, 2), (16739, 2), (16741, 1), (16742, 1), (16743, 1), (16745, 2), (16751, 1), (16754, 2), (16757, 1), (16759, 1), (16761, 2), (16765, 1), (16766, 1), (16769, 4), (16771, 2), (16773, 1), (16774, 1), (16779, 2), (16781, 1), (16782, 1), (16783, 1), (16786, 2), (16789, 1), (16790, 1), (16791, 1), (16793, 2), (16795, 2), (16797, 1), (16798, 1), (16799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero84F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos84F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck84F

#print axioms MonskyCheck84F.sel_zero84F
#print axioms MonskyCheck84F.sel_pos84F
