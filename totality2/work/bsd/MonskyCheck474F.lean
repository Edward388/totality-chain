/-
  bsd/MonskyCheck474F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 94601 ≤ n ≤ 94800, the lists of
  bsd/MonskyCheck474, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero474F   s₂(n) = 0 for every n in zeroList
    sel_pos474F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck474F
open MonskyCheck MonskyFast

def zeroList : List Nat := [94601, 94603, 94610, 94618, 94634, 94641, 94643, 94651, 94658, 94659, 94666, 94667, 94690, 94699, 94705, 94713, 94721, 94722, 94723, 94729, 94730, 94738, 94739, 94745, 94747, 94753, 94755, 94762, 94763, 94771, 94778, 94786, 94794]
def posList : List (Nat × Nat) := [(94602, 2), (94605, 1), (94606, 1), (94607, 3), (94609, 2), (94611, 2), (94613, 1), (94614, 1), (94615, 1), (94621, 1), (94623, 1), (94627, 2), (94629, 1), (94630, 1), (94631, 1), (94633, 2), (94637, 1), (94638, 1), (94639, 3), (94642, 2), (94645, 1), (94646, 1), (94647, 1), (94649, 2), (94654, 1), (94655, 3), (94657, 2), (94661, 1), (94663, 1), (94665, 2), (94669, 1), (94670, 1), (94673, 2), (94674, 2), (94677, 1), (94678, 1), (94679, 1), (94681, 2), (94682, 2), (94683, 2), (94685, 1), (94686, 1), (94687, 1), (94693, 1), (94694, 1), (94695, 1), (94697, 4), (94701, 1), (94702, 1), (94703, 1), (94706, 2), (94709, 1), (94710, 1), (94711, 1), (94714, 2), (94715, 2), (94718, 1), (94719, 1), (94726, 1), (94727, 1), (94731, 2), (94733, 1), (94735, 1), (94737, 2), (94741, 1), (94742, 1), (94746, 2), (94749, 1), (94751, 1), (94754, 2), (94757, 1), (94758, 1), (94759, 1), (94765, 1), (94767, 1), (94769, 2), (94773, 1), (94774, 1), (94777, 2), (94781, 1), (94782, 1), (94783, 3), (94785, 2), (94787, 2), (94789, 1), (94790, 1), (94791, 1), (94793, 2), (94795, 2), (94798, 1), (94799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero474F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos474F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck474F

#print axioms MonskyCheck474F.sel_zero474F
#print axioms MonskyCheck474F.sel_pos474F
