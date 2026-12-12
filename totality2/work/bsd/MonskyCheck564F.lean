/-
  bsd/MonskyCheck564F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 112601 ≤ n ≤ 112800, the lists of
  bsd/MonskyCheck564, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero564F   s₂(n) = 0 for every n in zeroList
    sel_pos564F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck564F
open MonskyCheck MonskyFast

def zeroList : List Nat := [112603, 112610, 112618, 112619, 112633, 112634, 112641, 112643, 112666, 112667, 112673, 112691, 112713, 112714, 112715, 112722, 112729, 112730, 112731, 112737, 112739, 112755, 112762, 112763, 112771, 112778, 112785, 112787, 112795]
def posList : List (Nat × Nat) := [(112601, 2), (112605, 1), (112606, 1), (112607, 3), (112609, 2), (112611, 2), (112613, 1), (112615, 1), (112621, 1), (112622, 1), (112623, 1), (112629, 1), (112630, 1), (112631, 1), (112637, 1), (112638, 1), (112639, 1), (112642, 4), (112645, 1), (112646, 1), (112647, 1), (112649, 2), (112654, 3), (112655, 1), (112657, 2), (112658, 2), (112661, 1), (112663, 1), (112665, 2), (112669, 1), (112670, 1), (112674, 2), (112678, 1), (112679, 3), (112681, 2), (112682, 2), (112683, 2), (112685, 1), (112686, 1), (112687, 1), (112690, 2), (112693, 1), (112695, 1), (112697, 2), (112699, 2), (112701, 1), (112702, 1), (112703, 1), (112705, 2), (112706, 2), (112709, 3), (112711, 1), (112717, 1), (112718, 1), (112719, 1), (112721, 2), (112726, 1), (112727, 3), (112733, 1), (112735, 1), (112738, 2), (112741, 1), (112742, 1), (112745, 2), (112746, 2), (112747, 2), (112751, 3), (112753, 2), (112754, 2), (112757, 1), (112758, 3), (112759, 1), (112765, 1), (112766, 1), (112767, 1), (112769, 2), (112773, 1), (112774, 1), (112777, 2), (112781, 1), (112782, 1), (112783, 1), (112786, 2), (112790, 1), (112791, 1), (112793, 2), (112794, 2), (112799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero564F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos564F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck564F

#print axioms MonskyCheck564F.sel_zero564F
#print axioms MonskyCheck564F.sel_pos564F
