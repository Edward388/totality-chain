/-
  bsd/MonskyCheck304F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 60601 ≤ n ≤ 60800, the lists of
  bsd/MonskyCheck304, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero304F   s₂(n) = 0 for every n in zeroList
    sel_pos304F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck304F
open MonskyCheck MonskyFast

def zeroList : List Nat := [60603, 60609, 60610, 60611, 60657, 60658, 60659, 60665, 60666, 60682, 60683, 60698, 60715, 60730, 60731, 60738, 60746, 60747, 60753, 60754, 60763, 60769, 60770, 60778, 60779, 60787, 60794]
def posList : List (Nat × Nat) := [(60601, 2), (60602, 2), (60605, 1), (60607, 1), (60614, 1), (60617, 2), (60618, 2), (60619, 2), (60622, 3), (60623, 1), (60626, 2), (60627, 2), (60629, 1), (60630, 1), (60631, 1), (60634, 2), (60635, 2), (60637, 1), (60638, 1), (60639, 3), (60641, 2), (60643, 2), (60645, 1), (60646, 1), (60647, 1), (60649, 2), (60653, 1), (60654, 1), (60655, 1), (60661, 1), (60663, 1), (60667, 2), (60670, 1), (60673, 2), (60674, 2), (60677, 1), (60679, 1), (60681, 2), (60685, 3), (60686, 1), (60689, 2), (60691, 2), (60693, 1), (60694, 1), (60695, 3), (60697, 2), (60699, 2), (60701, 3), (60702, 1), (60703, 1), (60706, 2), (60707, 2), (60709, 1), (60710, 1), (60713, 2), (60717, 1), (60718, 3), (60719, 1), (60721, 4), (60722, 4), (60726, 1), (60727, 1), (60729, 2), (60733, 1), (60734, 1), (60735, 1), (60737, 2), (60739, 2), (60743, 1), (60745, 2), (60749, 1), (60751, 1), (60755, 2), (60757, 1), (60758, 3), (60761, 2), (60762, 2), (60765, 1), (60766, 1), (60767, 3), (60771, 2), (60773, 1), (60774, 1), (60781, 3), (60782, 1), (60783, 1), (60785, 2), (60789, 1), (60790, 1), (60791, 1), (60793, 2), (60797, 1), (60798, 1), (60799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero304F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos304F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck304F

#print axioms MonskyCheck304F.sel_zero304F
#print axioms MonskyCheck304F.sel_pos304F
