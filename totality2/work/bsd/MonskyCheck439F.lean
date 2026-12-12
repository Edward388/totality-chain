/-
  bsd/MonskyCheck439F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 87601 ≤ n ≤ 87800, the lists of
  bsd/MonskyCheck439, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero439F   s₂(n) = 0 for every n in zeroList
    sel_pos439F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck439F
open MonskyCheck MonskyFast

def zeroList : List Nat := [87603, 87611, 87618, 87634, 87635, 87643, 87658, 87659, 87674, 87683, 87690, 87691, 87698, 87706, 87722, 87729, 87738, 87739, 87745, 87753, 87754, 87762, 87770, 87771]
def posList : List (Nat × Nat) := [(87601, 4), (87602, 2), (87605, 1), (87607, 1), (87609, 2), (87610, 2), (87613, 1), (87614, 3), (87617, 4), (87619, 2), (87621, 1), (87622, 1), (87623, 1), (87626, 2), (87627, 2), (87629, 1), (87630, 1), (87631, 1), (87637, 3), (87638, 1), (87639, 1), (87641, 2), (87645, 1), (87646, 1), (87647, 1), (87649, 2), (87653, 1), (87654, 1), (87655, 1), (87657, 2), (87662, 1), (87663, 1), (87665, 2), (87666, 2), (87667, 2), (87670, 1), (87671, 1), (87673, 2), (87677, 1), (87679, 1), (87681, 2), (87682, 2), (87685, 1), (87686, 1), (87689, 2), (87693, 1), (87694, 1), (87695, 1), (87697, 2), (87699, 2), (87701, 1), (87702, 3), (87703, 1), (87707, 2), (87709, 1), (87713, 2), (87715, 2), (87717, 1), (87718, 1), (87719, 1), (87721, 2), (87726, 1), (87727, 1), (87730, 2), (87731, 2), (87733, 1), (87734, 1), (87735, 1), (87737, 2), (87742, 1), (87743, 1), (87746, 2), (87747, 2), (87749, 1), (87751, 1), (87755, 2), (87757, 1), (87758, 1), (87761, 2), (87763, 2), (87765, 1), (87766, 1), (87767, 1), (87769, 2), (87773, 1), (87774, 1), (87778, 2), (87779, 2), (87781, 3), (87782, 1), (87783, 3), (87785, 2), (87787, 2), (87789, 1), (87790, 1), (87791, 1), (87793, 2), (87794, 2), (87797, 1), (87798, 1), (87799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero439F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos439F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck439F

#print axioms MonskyCheck439F.sel_zero439F
#print axioms MonskyCheck439F.sel_pos439F
