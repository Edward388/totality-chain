/-
  bsd/MonskyCheck274F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 54601 ≤ n ≤ 54800, the lists of
  bsd/MonskyCheck274, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero274F   s₂(n) = 0 for every n in zeroList
    sel_pos274F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck274F
open MonskyCheck MonskyFast

def zeroList : List Nat := [54602, 54609, 54611, 54618, 54619, 54626, 54633, 54659, 54667, 54681, 54690, 54691, 54697, 54699, 54707, 54714, 54715, 54731, 54746, 54753, 54755, 54762, 54769, 54770, 54771, 54779, 54787, 54794]
def posList : List (Nat × Nat) := [(54601, 2), (54605, 1), (54606, 1), (54607, 1), (54610, 2), (54613, 1), (54614, 1), (54615, 1), (54617, 2), (54622, 1), (54623, 1), (54627, 2), (54629, 1), (54631, 1), (54634, 2), (54637, 1), (54638, 3), (54641, 2), (54642, 2), (54643, 2), (54645, 1), (54646, 3), (54647, 1), (54649, 2), (54651, 2), (54653, 3), (54654, 1), (54655, 1), (54658, 2), (54661, 1), (54662, 1), (54663, 1), (54669, 1), (54670, 1), (54671, 3), (54673, 2), (54674, 2), (54677, 1), (54678, 1), (54679, 1), (54682, 2), (54683, 2), (54685, 1), (54686, 1), (54687, 1), (54689, 4), (54694, 1), (54695, 1), (54698, 2), (54701, 1), (54703, 1), (54705, 2), (54706, 2), (54709, 1), (54710, 1), (54713, 2), (54717, 1), (54718, 1), (54719, 1), (54721, 2), (54722, 2), (54723, 2), (54726, 1), (54727, 1), (54730, 2), (54734, 1), (54735, 1), (54737, 2), (54739, 2), (54741, 1), (54742, 1), (54743, 1), (54745, 2), (54749, 1), (54751, 1), (54754, 2), (54757, 3), (54758, 1), (54759, 1), (54761, 2), (54763, 2), (54766, 1), (54767, 1), (54773, 1), (54778, 2), (54781, 3), (54785, 2), (54786, 2), (54789, 1), (54790, 1), (54791, 1), (54793, 2), (54795, 2), (54797, 3), (54798, 1), (54799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero274F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos274F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck274F

#print axioms MonskyCheck274F.sel_zero274F
#print axioms MonskyCheck274F.sel_pos274F
