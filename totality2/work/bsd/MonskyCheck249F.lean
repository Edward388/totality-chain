/-
  bsd/MonskyCheck249F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 49601 ≤ n ≤ 49800, the lists of
  bsd/MonskyCheck249, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero249F   s₂(n) = 0 for every n in zeroList
    sel_pos249F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck249F
open MonskyCheck MonskyFast

def zeroList : List Nat := [49603, 49627, 49634, 49641, 49642, 49649, 49651, 49658, 49659, 49665, 49666, 49667, 49674, 49691, 49722, 49723, 49730, 49737, 49738, 49739, 49746, 49747, 49753, 49754, 49755, 49762, 49771, 49777, 49786, 49787, 49795]
def posList : List (Nat × Nat) := [(49601, 4), (49602, 2), (49605, 1), (49606, 1), (49607, 3), (49609, 2), (49611, 2), (49613, 1), (49614, 1), (49615, 1), (49618, 2), (49621, 1), (49622, 1), (49623, 1), (49629, 1), (49630, 1), (49631, 3), (49633, 2), (49638, 1), (49639, 1), (49643, 2), (49645, 3), (49646, 1), (49647, 1), (49654, 1), (49655, 1), (49657, 2), (49661, 3), (49663, 1), (49669, 1), (49670, 1), (49673, 2), (49677, 1), (49678, 1), (49679, 1), (49681, 2), (49682, 2), (49683, 2), (49685, 1), (49687, 1), (49690, 2), (49693, 1), (49694, 1), (49695, 1), (49697, 2), (49699, 2), (49701, 1), (49702, 1), (49703, 1), (49705, 2), (49706, 2), (49709, 1), (49710, 1), (49711, 1), (49713, 2), (49714, 2), (49715, 2), (49717, 1), (49718, 1), (49719, 1), (49721, 2), (49727, 1), (49733, 1), (49741, 1), (49742, 1), (49745, 2), (49749, 1), (49751, 1), (49757, 1), (49758, 1), (49759, 1), (49763, 2), (49765, 3), (49766, 1), (49767, 1), (49769, 2), (49773, 1), (49774, 3), (49778, 2), (49781, 1), (49782, 1), (49783, 1), (49785, 2), (49789, 1), (49790, 1), (49791, 1), (49793, 2), (49794, 2), (49798, 1), (49799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero249F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos249F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck249F

#print axioms MonskyCheck249F.sel_zero249F
#print axioms MonskyCheck249F.sel_pos249F
