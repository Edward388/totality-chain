/-
  bsd/MonskyCheck259F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 51601 ≤ n ≤ 51800, the lists of
  bsd/MonskyCheck259, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero259F   s₂(n) = 0 for every n in zeroList
    sel_pos259F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck259F
open MonskyCheck MonskyFast

def zeroList : List Nat := [51601, 51603, 51609, 51611, 51618, 51619, 51634, 51657, 51658, 51659, 51681, 51683, 51690, 51691, 51699, 51706, 51707, 51715, 51729, 51730, 51738, 51739, 51747, 51754, 51762, 51770, 51787]
def posList : List (Nat × Nat) := [(51602, 2), (51605, 3), (51607, 1), (51610, 2), (51613, 1), (51614, 1), (51617, 2), (51621, 1), (51622, 1), (51626, 2), (51627, 2), (51629, 1), (51630, 1), (51631, 1), (51635, 2), (51637, 1), (51638, 1), (51639, 1), (51641, 2), (51643, 2), (51645, 1), (51647, 1), (51649, 2), (51653, 1), (51654, 1), (51655, 1), (51661, 1), (51662, 1), (51663, 1), (51665, 2), (51666, 2), (51670, 1), (51671, 1), (51673, 2), (51674, 2), (51677, 1), (51679, 1), (51682, 2), (51685, 1), (51686, 1), (51689, 2), (51693, 1), (51694, 1), (51697, 4), (51698, 2), (51701, 1), (51702, 1), (51703, 1), (51709, 1), (51710, 1), (51711, 1), (51713, 2), (51717, 1), (51718, 1), (51719, 1), (51721, 2), (51722, 2), (51726, 1), (51727, 3), (51733, 1), (51734, 1), (51735, 1), (51737, 2), (51742, 3), (51743, 1), (51745, 2), (51746, 2), (51749, 1), (51751, 3), (51753, 2), (51755, 2), (51757, 1), (51758, 3), (51761, 2), (51763, 2), (51765, 1), (51766, 1), (51767, 1), (51769, 2), (51771, 2), (51773, 1), (51774, 1), (51778, 2), (51779, 2), (51781, 1), (51782, 1), (51783, 1), (51785, 2), (51789, 1), (51790, 1), (51791, 1), (51794, 2), (51797, 1), (51798, 3), (51799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero259F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos259F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck259F

#print axioms MonskyCheck259F.sel_zero259F
#print axioms MonskyCheck259F.sel_pos259F
