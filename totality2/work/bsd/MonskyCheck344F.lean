/-
  bsd/MonskyCheck344F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 68601 ≤ n ≤ 68800, the lists of
  bsd/MonskyCheck344, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero344F   s₂(n) = 0 for every n in zeroList
    sel_pos344F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck344F
open MonskyCheck MonskyFast

def zeroList : List Nat := [68602, 68603, 68609, 68611, 68617, 68619, 68635, 68641, 68658, 68659, 68666, 68683, 68690, 68699, 68705, 68707, 68721, 68739, 68745, 68761, 68762, 68771, 68779, 68786, 68794]
def posList : List (Nat × Nat) := [(68601, 2), (68605, 3), (68606, 1), (68610, 2), (68613, 1), (68615, 1), (68618, 2), (68621, 1), (68622, 1), (68623, 1), (68626, 2), (68627, 2), (68629, 1), (68630, 1), (68631, 1), (68633, 2), (68637, 1), (68638, 1), (68639, 1), (68642, 2), (68645, 3), (68646, 1), (68647, 1), (68653, 3), (68654, 1), (68655, 1), (68657, 2), (68662, 1), (68663, 1), (68665, 2), (68667, 2), (68669, 1), (68671, 1), (68673, 2), (68674, 2), (68677, 1), (68678, 1), (68681, 2), (68682, 2), (68685, 1), (68686, 1), (68687, 1), (68689, 2), (68691, 2), (68693, 3), (68695, 1), (68701, 3), (68702, 1), (68703, 1), (68709, 1), (68710, 1), (68711, 1), (68713, 2), (68714, 2), (68717, 1), (68718, 1), (68719, 1), (68722, 2), (68723, 2), (68726, 1), (68727, 1), (68729, 2), (68730, 2), (68731, 2), (68734, 1), (68735, 1), (68737, 2), (68738, 2), (68741, 3), (68743, 1), (68746, 2), (68749, 1), (68753, 2), (68754, 2), (68755, 2), (68757, 1), (68758, 1), (68759, 1), (68763, 2), (68765, 1), (68766, 1), (68767, 1), (68773, 1), (68774, 1), (68777, 2), (68781, 1), (68785, 2), (68789, 3), (68790, 1), (68791, 1), (68793, 2), (68795, 2), (68797, 1), (68798, 1), (68799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero344F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos344F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck344F

#print axioms MonskyCheck344F.sel_zero344F
#print axioms MonskyCheck344F.sel_pos344F
