/-
  bsd/MonskyCheck284F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 56601 ≤ n ≤ 56800, the lists of
  bsd/MonskyCheck284, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero284F   s₂(n) = 0 for every n in zeroList
    sel_pos284F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck284F
open MonskyCheck MonskyFast

def zeroList : List Nat := [56611, 56617, 56618, 56634, 56643, 56659, 56665, 56674, 56689, 56690, 56697, 56698, 56706, 56714, 56723, 56731, 56738, 56746, 56747, 56771, 56778, 56779, 56793, 56795]
def posList : List (Nat × Nat) := [(56602, 2), (56605, 3), (56606, 1), (56607, 1), (56609, 2), (56613, 1), (56614, 1), (56621, 1), (56622, 1), (56623, 3), (56626, 2), (56627, 2), (56629, 1), (56630, 3), (56631, 1), (56633, 2), (56635, 2), (56638, 1), (56639, 1), (56641, 2), (56642, 2), (56645, 3), (56647, 1), (56649, 2), (56651, 2), (56653, 3), (56654, 1), (56657, 2), (56658, 2), (56661, 3), (56662, 1), (56663, 1), (56666, 2), (56667, 2), (56669, 3), (56670, 1), (56671, 1), (56678, 3), (56679, 1), (56681, 2), (56683, 2), (56685, 1), (56686, 1), (56687, 1), (56694, 1), (56695, 1), (56701, 1), (56702, 1), (56703, 1), (56705, 2), (56707, 2), (56710, 1), (56711, 1), (56713, 2), (56715, 2), (56717, 1), (56719, 1), (56721, 2), (56722, 2), (56726, 3), (56729, 2), (56730, 2), (56733, 1), (56734, 1), (56735, 1), (56737, 2), (56739, 2), (56741, 1), (56743, 1), (56751, 1), (56753, 2), (56755, 2), (56757, 1), (56758, 1), (56759, 1), (56761, 2), (56762, 2), (56765, 1), (56766, 1), (56767, 1), (56769, 2), (56770, 2), (56773, 1), (56774, 1), (56777, 2), (56782, 1), (56783, 1), (56785, 4), (56786, 2), (56787, 2), (56789, 1), (56794, 2), (56797, 5), (56798, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero284F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos284F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck284F

#print axioms MonskyCheck284F.sel_zero284F
#print axioms MonskyCheck284F.sel_pos284F
