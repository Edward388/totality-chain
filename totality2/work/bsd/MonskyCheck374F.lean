/-
  bsd/MonskyCheck374F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 74601 ≤ n ≤ 74800, the lists of
  bsd/MonskyCheck374, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero374F   s₂(n) = 0 for every n in zeroList
    sel_pos374F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck374F
open MonskyCheck MonskyFast

def zeroList : List Nat := [74602, 74611, 74617, 74618, 74634, 74635, 74643, 74649, 74651, 74689, 74690, 74699, 74705, 74706, 74707, 74714, 74721, 74723, 74730, 74731, 74746, 74747, 74753, 74769, 74770, 74771, 74779, 74786, 74787, 74793, 74794, 74795]
def posList : List (Nat × Nat) := [(74603, 2), (74605, 1), (74607, 1), (74609, 2), (74613, 1), (74614, 1), (74615, 1), (74621, 1), (74622, 1), (74623, 1), (74626, 2), (74629, 1), (74630, 1), (74631, 1), (74633, 2), (74638, 1), (74639, 1), (74641, 2), (74642, 2), (74645, 3), (74647, 1), (74653, 1), (74654, 1), (74658, 2), (74659, 2), (74661, 1), (74662, 1), (74663, 1), (74665, 2), (74666, 2), (74667, 2), (74669, 1), (74670, 1), (74671, 1), (74674, 2), (74677, 1), (74678, 1), (74679, 1), (74681, 2), (74683, 2), (74685, 1), (74686, 1), (74687, 1), (74693, 1), (74694, 3), (74695, 1), (74697, 2), (74701, 1), (74702, 3), (74703, 3), (74710, 1), (74711, 1), (74713, 2), (74715, 2), (74717, 1), (74719, 1), (74722, 2), (74726, 1), (74729, 2), (74733, 1), (74734, 1), (74735, 1), (74737, 2), (74738, 2), (74739, 2), (74741, 1), (74742, 3), (74743, 1), (74749, 1), (74751, 1), (74755, 2), (74757, 1), (74758, 1), (74759, 1), (74761, 2), (74762, 2), (74765, 1), (74766, 1), (74767, 1), (74773, 1), (74777, 2), (74782, 1), (74783, 3), (74785, 2), (74789, 1), (74791, 1), (74797, 1), (74798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero374F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos374F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck374F

#print axioms MonskyCheck374F.sel_zero374F
#print axioms MonskyCheck374F.sel_pos374F
