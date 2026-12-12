/-
  bsd/MonskyCheck689F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 137601 ≤ n ≤ 137800, the lists of
  bsd/MonskyCheck689, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero689F   s₂(n) = 0 for every n in zeroList
    sel_pos689F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck689F
open MonskyCheck MonskyFast

def zeroList : List Nat := [137602, 137603, 137611, 137617, 137626, 137627, 137635, 137642, 137649, 137651, 137659, 137665, 137681, 137683, 137697, 137699, 137707, 137714, 137721, 137722, 137723, 137729, 137730, 137731, 137738, 137747, 137769, 137770, 137771, 137778, 137786, 137793, 137795]
def posList : List (Nat × Nat) := [(137605, 1), (137606, 1), (137607, 1), (137609, 4), (137613, 3), (137614, 1), (137615, 1), (137618, 2), (137621, 1), (137622, 1), (137623, 1), (137629, 1), (137630, 1), (137631, 1), (137633, 2), (137634, 2), (137638, 1), (137639, 1), (137643, 4), (137645, 3), (137647, 1), (137653, 1), (137654, 3), (137657, 2), (137658, 2), (137661, 1), (137662, 1), (137663, 1), (137666, 2), (137667, 2), (137669, 3), (137670, 1), (137671, 3), (137674, 2), (137678, 5), (137679, 1), (137685, 1), (137686, 3), (137687, 1), (137689, 2), (137693, 1), (137694, 3), (137695, 1), (137701, 1), (137702, 1), (137703, 1), (137705, 2), (137706, 2), (137710, 1), (137711, 1), (137713, 2), (137715, 2), (137717, 3), (137719, 1), (137726, 1), (137733, 1), (137734, 1), (137737, 2), (137741, 3), (137742, 1), (137743, 1), (137746, 2), (137749, 1), (137751, 1), (137753, 2), (137755, 2), (137757, 1), (137758, 1), (137759, 1), (137761, 2), (137762, 2), (137765, 1), (137766, 1), (137767, 3), (137773, 1), (137774, 1), (137777, 2), (137779, 2), (137782, 1), (137783, 1), (137785, 2), (137787, 2), (137789, 1), (137791, 1), (137794, 2), (137797, 1), (137798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero689F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos689F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck689F

#print axioms MonskyCheck689F.sel_zero689F
#print axioms MonskyCheck689F.sel_pos689F
