/-
  bsd/MonskyCheck414F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 82601 ≤ n ≤ 82800, the lists of
  bsd/MonskyCheck414, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero414F   s₂(n) = 0 for every n in zeroList
    sel_pos414F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck414F
open MonskyCheck MonskyFast

def zeroList : List Nat := [82603, 82610, 82617, 82619, 82626, 82627, 82635, 82651, 82658, 82659, 82666, 82667, 82682, 82690, 82698, 82699, 82706, 82713, 82714, 82723, 82730, 82731, 82747, 82753, 82762, 82763, 82770, 82777, 82778, 82779, 82787]
def posList : List (Nat × Nat) := [(82601, 2), (82605, 1), (82606, 3), (82607, 1), (82609, 2), (82613, 1), (82615, 1), (82618, 2), (82621, 1), (82622, 1), (82623, 1), (82630, 1), (82631, 1), (82633, 2), (82634, 2), (82637, 3), (82639, 1), (82642, 2), (82645, 3), (82649, 2), (82653, 1), (82655, 3), (82657, 2), (82661, 1), (82662, 3), (82670, 1), (82671, 1), (82673, 2), (82677, 1), (82678, 3), (82679, 1), (82681, 4), (82685, 1), (82686, 1), (82687, 1), (82689, 2), (82691, 2), (82693, 3), (82694, 1), (82695, 1), (82697, 4), (82702, 1), (82703, 3), (82705, 2), (82707, 2), (82709, 1), (82711, 1), (82715, 2), (82717, 1), (82718, 1), (82721, 2), (82722, 2), (82726, 1), (82727, 1), (82729, 2), (82733, 3), (82734, 1), (82735, 1), (82738, 4), (82739, 2), (82741, 1), (82742, 1), (82743, 1), (82745, 2), (82749, 1), (82751, 1), (82754, 2), (82757, 1), (82758, 1), (82759, 1), (82765, 1), (82766, 1), (82767, 1), (82769, 2), (82771, 2), (82774, 1), (82781, 1), (82783, 1), (82785, 2), (82786, 2), (82789, 1), (82790, 1), (82793, 2), (82794, 2), (82795, 2), (82797, 1), (82798, 1), (82799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero414F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos414F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck414F

#print axioms MonskyCheck414F.sel_zero414F
#print axioms MonskyCheck414F.sel_pos414F
