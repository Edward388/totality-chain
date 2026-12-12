/-
  bsd/MonskyCheck354F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 70601 ≤ n ≤ 70800, the lists of
  bsd/MonskyCheck354, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero354F   s₂(n) = 0 for every n in zeroList
    sel_pos354F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck354F
open MonskyCheck MonskyFast

def zeroList : List Nat := [70610, 70611, 70617, 70619, 70627, 70633, 70634, 70649, 70651, 70665, 70666, 70667, 70674, 70682, 70683, 70689, 70690, 70697, 70715, 70723, 70737, 70746, 70755, 70762, 70771, 70778]
def posList : List (Nat × Nat) := [(70601, 2), (70603, 2), (70606, 1), (70607, 1), (70613, 1), (70615, 1), (70618, 2), (70621, 1), (70622, 1), (70626, 2), (70629, 1), (70630, 3), (70631, 1), (70635, 2), (70637, 1), (70638, 1), (70639, 1), (70643, 2), (70645, 3), (70646, 1), (70647, 1), (70653, 1), (70654, 1), (70655, 1), (70657, 2), (70661, 1), (70662, 1), (70663, 1), (70669, 3), (70670, 1), (70671, 1), (70673, 2), (70678, 1), (70679, 1), (70681, 2), (70685, 1), (70687, 1), (70691, 2), (70693, 1), (70694, 1), (70698, 2), (70701, 1), (70702, 1), (70703, 1), (70705, 2), (70706, 2), (70709, 1), (70710, 1), (70711, 3), (70714, 2), (70717, 1), (70718, 1), (70719, 1), (70721, 2), (70726, 1), (70727, 1), (70729, 2), (70730, 2), (70733, 1), (70734, 1), (70735, 1), (70738, 4), (70739, 2), (70741, 1), (70742, 3), (70743, 1), (70745, 2), (70747, 2), (70751, 1), (70753, 2), (70754, 2), (70757, 1), (70759, 1), (70761, 2), (70763, 2), (70765, 1), (70766, 3), (70769, 2), (70770, 2), (70773, 1), (70774, 3), (70777, 2), (70779, 2), (70781, 3), (70782, 1), (70783, 1), (70786, 2), (70787, 2), (70789, 3), (70790, 1), (70791, 1), (70793, 2), (70795, 2), (70797, 1), (70798, 1), (70799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero354F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos354F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck354F

#print axioms MonskyCheck354F.sel_zero354F
#print axioms MonskyCheck354F.sel_pos354F
