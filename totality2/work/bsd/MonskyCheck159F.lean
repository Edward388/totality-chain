/-
  bsd/MonskyCheck159F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 31601 ≤ n ≤ 31800, the lists of
  bsd/MonskyCheck159, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero159F   s₂(n) = 0 for every n in zeroList
    sel_pos159F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck159F
open MonskyCheck MonskyFast

def zeroList : List Nat := [31602, 31610, 31611, 31627, 31642, 31643, 31651, 31658, 31659, 31667, 31673, 31683, 31691, 31699, 31706, 31714, 31715, 31722, 31723, 31730, 31737, 31738, 31739, 31745, 31754, 31771, 31777, 31794]
def posList : List (Nat × Nat) := [(31601, 2), (31606, 1), (31607, 1), (31609, 2), (31613, 1), (31614, 1), (31615, 1), (31618, 2), (31619, 2), (31621, 1), (31622, 3), (31623, 1), (31629, 1), (31630, 1), (31631, 1), (31633, 2), (31634, 2), (31637, 3), (31638, 1), (31639, 1), (31641, 2), (31645, 3), (31646, 1), (31647, 1), (31649, 2), (31655, 1), (31657, 2), (31661, 1), (31663, 1), (31665, 2), (31666, 2), (31669, 1), (31670, 1), (31674, 2), (31677, 1), (31678, 3), (31679, 1), (31681, 2), (31682, 2), (31685, 1), (31686, 3), (31687, 1), (31690, 2), (31693, 1), (31694, 1), (31695, 1), (31697, 2), (31701, 1), (31705, 2), (31709, 1), (31710, 1), (31711, 1), (31717, 3), (31718, 1), (31719, 3), (31721, 2), (31726, 1), (31727, 1), (31729, 2), (31731, 2), (31733, 3), (31735, 1), (31741, 1), (31742, 1), (31746, 2), (31747, 2), (31749, 1), (31751, 1), (31753, 2), (31755, 2), (31757, 1), (31758, 1), (31759, 1), (31762, 2), (31763, 2), (31765, 1), (31766, 1), (31767, 1), (31769, 2), (31773, 3), (31774, 1), (31778, 2), (31781, 1), (31782, 1), (31783, 1), (31785, 2), (31786, 2), (31787, 2), (31789, 1), (31791, 1), (31793, 2), (31795, 2), (31798, 1), (31799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero159F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos159F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck159F

#print axioms MonskyCheck159F.sel_zero159F
#print axioms MonskyCheck159F.sel_pos159F
