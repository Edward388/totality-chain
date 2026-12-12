/-
  bsd/MonskyCheck479F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 95601 ≤ n ≤ 95800, the lists of
  bsd/MonskyCheck479, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero479F   s₂(n) = 0 for every n in zeroList
    sel_pos479F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck479F
open MonskyCheck MonskyFast

def zeroList : List Nat := [95601, 95602, 95603, 95609, 95610, 95611, 95626, 95641, 95642, 95649, 95651, 95673, 95674, 95681, 95682, 95683, 95689, 95698, 95699, 95707, 95721, 95722, 95723, 95731, 95738, 95745, 95747, 95761, 95763, 95777, 95794]
def posList : List (Nat × Nat) := [(95605, 3), (95606, 1), (95613, 1), (95614, 1), (95615, 1), (95617, 2), (95618, 2), (95619, 2), (95621, 1), (95622, 3), (95623, 1), (95627, 2), (95629, 1), (95630, 1), (95631, 1), (95633, 2), (95635, 2), (95637, 1), (95638, 1), (95639, 1), (95645, 1), (95646, 1), (95647, 1), (95653, 3), (95655, 1), (95657, 2), (95658, 2), (95662, 3), (95663, 3), (95666, 2), (95667, 2), (95669, 1), (95671, 1), (95677, 1), (95678, 1), (95685, 1), (95686, 1), (95687, 3), (95690, 2), (95691, 2), (95693, 5), (95694, 1), (95695, 1), (95701, 1), (95702, 1), (95703, 3), (95705, 2), (95709, 1), (95710, 1), (95713, 2), (95714, 2), (95717, 1), (95718, 1), (95719, 1), (95726, 1), (95727, 1), (95729, 2), (95730, 2), (95734, 1), (95735, 3), (95737, 2), (95739, 2), (95741, 1), (95743, 1), (95753, 2), (95754, 2), (95755, 2), (95757, 1), (95758, 1), (95759, 3), (95762, 2), (95765, 1), (95766, 1), (95767, 1), (95770, 2), (95771, 2), (95773, 1), (95774, 3), (95781, 3), (95782, 1), (95783, 1), (95785, 2), (95786, 2), (95789, 1), (95790, 1), (95791, 1), (95793, 2), (95797, 1), (95798, 1), (95799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero479F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos479F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck479F

#print axioms MonskyCheck479F.sel_zero479F
#print axioms MonskyCheck479F.sel_pos479F
