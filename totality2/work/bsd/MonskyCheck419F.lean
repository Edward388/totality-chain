/-
  bsd/MonskyCheck419F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 83601 ≤ n ≤ 83800, the lists of
  bsd/MonskyCheck419, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero419F   s₂(n) = 0 for every n in zeroList
    sel_pos419F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck419F
open MonskyCheck MonskyFast

def zeroList : List Nat := [83603, 83626, 83633, 83634, 83635, 83642, 83649, 83657, 83659, 83666, 83674, 83683, 83697, 83706, 83707, 83714, 83721, 83730, 83731, 83746, 83747, 83755, 83769, 83770, 83778, 83786, 83787]
def posList : List (Nat × Nat) := [(83602, 2), (83605, 1), (83606, 1), (83609, 2), (83613, 1), (83614, 3), (83615, 1), (83617, 2), (83618, 2), (83621, 1), (83622, 1), (83623, 1), (83627, 2), (83629, 1), (83630, 1), (83631, 1), (83638, 3), (83639, 1), (83641, 2), (83645, 3), (83647, 3), (83651, 2), (83653, 1), (83654, 1), (83658, 2), (83661, 1), (83662, 1), (83663, 1), (83665, 2), (83669, 1), (83670, 1), (83671, 3), (83677, 1), (83678, 1), (83679, 1), (83681, 2), (83685, 1), (83686, 1), (83687, 1), (83689, 2), (83690, 2), (83693, 1), (83694, 1), (83695, 3), (83698, 2), (83699, 2), (83701, 1), (83702, 1), (83703, 1), (83705, 2), (83710, 1), (83711, 1), (83713, 2), (83715, 2), (83717, 1), (83719, 1), (83722, 2), (83723, 2), (83726, 1), (83729, 2), (83733, 1), (83734, 1), (83735, 1), (83737, 2), (83738, 2), (83739, 2), (83742, 1), (83743, 1), (83749, 1), (83751, 1), (83753, 2), (83757, 1), (83758, 1), (83759, 1), (83761, 2), (83762, 4), (83765, 1), (83766, 1), (83767, 1), (83771, 2), (83773, 1), (83774, 1), (83777, 2), (83779, 2), (83782, 1), (83783, 1), (83785, 2), (83789, 1), (83791, 1), (83793, 2), (83794, 2), (83795, 2), (83797, 1), (83798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero419F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos419F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck419F

#print axioms MonskyCheck419F.sel_zero419F
#print axioms MonskyCheck419F.sel_pos419F
