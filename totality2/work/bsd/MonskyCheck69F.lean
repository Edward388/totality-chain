/-
  bsd/MonskyCheck69F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 13601 ≤ n ≤ 13800, the lists of
  bsd/MonskyCheck69, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero69F   s₂(n) = 0 for every n in zeroList
    sel_pos69F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck69F
open MonskyCheck MonskyFast

def zeroList : List Nat := [13602, 13603, 13618, 13619, 13627, 13641, 13642, 13643, 13651, 13658, 13659, 13667, 13674, 13691, 13722, 13723, 13730, 13731, 13737, 13738, 13739, 13747, 13755, 13763, 13771, 13787]
def posList : List (Nat × Nat) := [(13601, 2), (13605, 1), (13606, 1), (13607, 1), (13609, 2), (13610, 2), (13611, 2), (13613, 1), (13614, 1), (13615, 1), (13621, 1), (13623, 1), (13629, 1), (13630, 1), (13631, 1), (13633, 2), (13634, 2), (13637, 3), (13638, 1), (13639, 3), (13645, 3), (13646, 1), (13647, 1), (13649, 2), (13654, 1), (13655, 1), (13657, 2), (13661, 1), (13663, 1), (13665, 2), (13666, 2), (13669, 1), (13670, 1), (13677, 3), (13678, 3), (13679, 1), (13681, 2), (13682, 2), (13683, 2), (13685, 3), (13686, 3), (13687, 1), (13693, 1), (13694, 1), (13695, 1), (13697, 2), (13699, 2), (13701, 1), (13702, 1), (13703, 1), (13705, 2), (13706, 2), (13709, 1), (13710, 1), (13711, 1), (13713, 2), (13714, 2), (13715, 2), (13717, 1), (13719, 1), (13721, 2), (13726, 1), (13727, 3), (13729, 2), (13733, 1), (13735, 1), (13741, 1), (13742, 1), (13745, 2), (13746, 2), (13749, 1), (13751, 1), (13753, 2), (13757, 1), (13758, 1), (13759, 1), (13762, 2), (13765, 1), (13766, 1), (13767, 1), (13773, 1), (13774, 1), (13777, 2), (13781, 1), (13782, 1), (13783, 1), (13785, 2), (13786, 2), (13789, 1), (13790, 1), (13791, 1), (13793, 2), (13795, 2), (13798, 1), (13799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero69F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos69F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck69F

#print axioms MonskyCheck69F.sel_zero69F
#print axioms MonskyCheck69F.sel_pos69F
