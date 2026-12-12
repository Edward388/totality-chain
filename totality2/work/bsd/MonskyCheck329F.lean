/-
  bsd/MonskyCheck329F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 65601 ≤ n ≤ 65800, the lists of
  bsd/MonskyCheck329, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero329F   s₂(n) = 0 for every n in zeroList
    sel_pos329F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck329F
open MonskyCheck MonskyFast

def zeroList : List Nat := [65626, 65627, 65634, 65635, 65643, 65651, 65658, 65665, 65681, 65683, 65689, 65697, 65698, 65699, 65706, 65707, 65714, 65715, 65721, 65722, 65723, 65730, 65731, 65738, 65739, 65747, 65762, 65769, 65770, 65771, 65779, 65785, 65787, 65793, 65794]
def posList : List (Nat × Nat) := [(65602, 2), (65605, 3), (65606, 1), (65607, 1), (65609, 2), (65613, 1), (65614, 1), (65615, 1), (65617, 2), (65618, 2), (65621, 1), (65622, 1), (65623, 3), (65629, 1), (65630, 1), (65631, 1), (65633, 2), (65638, 1), (65639, 3), (65641, 4), (65642, 2), (65645, 1), (65647, 1), (65649, 2), (65653, 3), (65654, 1), (65657, 2), (65659, 2), (65661, 1), (65662, 1), (65663, 1), (65666, 2), (65667, 2), (65669, 3), (65670, 1), (65671, 3), (65674, 2), (65677, 1), (65678, 1), (65679, 1), (65685, 1), (65686, 1), (65687, 1), (65690, 2), (65693, 1), (65694, 1), (65695, 1), (65701, 1), (65705, 2), (65710, 1), (65711, 1), (65713, 2), (65717, 1), (65719, 1), (65726, 1), (65729, 2), (65733, 1), (65734, 1), (65735, 1), (65737, 2), (65742, 1), (65743, 1), (65746, 2), (65749, 3), (65751, 1), (65753, 2), (65755, 2), (65757, 1), (65759, 1), (65761, 2), (65765, 1), (65766, 3), (65767, 1), (65773, 1), (65774, 1), (65777, 2), (65778, 2), (65782, 1), (65783, 1), (65786, 2), (65789, 1), (65791, 1), (65795, 2), (65797, 1), (65798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero329F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos329F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck329F

#print axioms MonskyCheck329F.sel_zero329F
#print axioms MonskyCheck329F.sel_pos329F
