/-
  bsd/MonskyCheck154F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 30601 ≤ n ≤ 30800, the lists of
  bsd/MonskyCheck154, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero154F   s₂(n) = 0 for every n in zeroList
    sel_pos154F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck154F
open MonskyCheck MonskyFast

def zeroList : List Nat := [30610, 30611, 30633, 30635, 30642, 30643, 30651, 30657, 30666, 30698, 30706, 30707, 30714, 30715, 30729, 30738, 30746, 30761, 30763, 30777, 30785, 30795]
def posList : List (Nat × Nat) := [(30601, 2), (30602, 2), (30605, 3), (30606, 1), (30607, 1), (30614, 1), (30615, 1), (30617, 4), (30619, 2), (30621, 1), (30622, 1), (30623, 1), (30626, 2), (30629, 3), (30630, 1), (30631, 1), (30637, 1), (30638, 1), (30639, 1), (30641, 2), (30646, 1), (30647, 1), (30649, 2), (30653, 3), (30655, 1), (30658, 2), (30659, 2), (30661, 1), (30662, 1), (30665, 2), (30667, 2), (30669, 1), (30670, 1), (30671, 1), (30673, 2), (30677, 1), (30678, 3), (30679, 1), (30683, 2), (30686, 1), (30687, 1), (30689, 2), (30691, 2), (30693, 1), (30694, 1), (30695, 1), (30697, 2), (30701, 1), (30702, 1), (30703, 1), (30705, 2), (30709, 1), (30710, 1), (30711, 1), (30713, 2), (30718, 1), (30719, 1), (30721, 2), (30722, 2), (30727, 1), (30730, 2), (30731, 2), (30733, 1), (30737, 2), (30739, 2), (30741, 1), (30742, 3), (30743, 1), (30745, 2), (30747, 2), (30749, 1), (30751, 3), (30754, 2), (30755, 2), (30757, 1), (30759, 1), (30765, 1), (30766, 1), (30767, 1), (30769, 2), (30770, 2), (30773, 1), (30774, 1), (30778, 2), (30779, 2), (30781, 1), (30782, 1), (30783, 1), (30786, 2), (30787, 2), (30790, 1), (30791, 1), (30793, 2), (30794, 2), (30797, 3), (30799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero154F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos154F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck154F

#print axioms MonskyCheck154F.sel_zero154F
#print axioms MonskyCheck154F.sel_pos154F
