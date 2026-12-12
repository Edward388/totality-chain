/-
  bsd/MonskyCheck434F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 86601 ≤ n ≤ 86800, the lists of
  bsd/MonskyCheck434, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero434F   s₂(n) = 0 for every n in zeroList
    sel_pos434F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck434F
open MonskyCheck MonskyFast

def zeroList : List Nat := [86601, 86602, 86603, 86618, 86627, 86635, 86649, 86667, 86690, 86713, 86721, 86722, 86731, 86739, 86745, 86746, 86754, 86770, 86771, 86777, 86793, 86794]
def posList : List (Nat × Nat) := [(86605, 3), (86606, 1), (86609, 2), (86610, 2), (86611, 2), (86613, 1), (86614, 1), (86615, 1), (86617, 2), (86619, 2), (86621, 1), (86622, 1), (86626, 2), (86629, 1), (86630, 1), (86631, 1), (86633, 2), (86637, 1), (86638, 1), (86639, 3), (86641, 2), (86642, 2), (86645, 1), (86646, 1), (86647, 1), (86651, 2), (86653, 1), (86654, 1), (86655, 1), (86657, 4), (86658, 2), (86659, 2), (86662, 1), (86663, 1), (86665, 2), (86666, 2), (86669, 1), (86671, 1), (86673, 2), (86674, 2), (86677, 1), (86678, 3), (86682, 2), (86683, 2), (86685, 1), (86686, 3), (86687, 1), (86689, 2), (86691, 2), (86693, 1), (86694, 3), (86695, 1), (86698, 2), (86699, 2), (86701, 3), (86702, 1), (86703, 1), (86705, 2), (86707, 2), (86709, 1), (86710, 1), (86711, 1), (86714, 2), (86717, 3), (86718, 1), (86719, 1), (86723, 2), (86726, 1), (86727, 1), (86729, 2), (86734, 3), (86735, 1), (86737, 2), (86738, 2), (86741, 1), (86743, 1), (86747, 2), (86749, 3), (86753, 2), (86755, 2), (86758, 1), (86759, 1), (86761, 2), (86762, 2), (86763, 2), (86765, 1), (86766, 1), (86767, 1), (86773, 1), (86774, 1), (86781, 1), (86782, 1), (86783, 1), (86785, 2), (86786, 2), (86789, 1), (86790, 3), (86791, 1), (86795, 2), (86797, 1), (86798, 1), (86799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero434F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos434F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck434F

#print axioms MonskyCheck434F.sel_zero434F
#print axioms MonskyCheck434F.sel_pos434F
