/-
  bsd/MonskyCheck604F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 120601 ≤ n ≤ 120800, the lists of
  bsd/MonskyCheck604, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero604F   s₂(n) = 0 for every n in zeroList
    sel_pos604F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck604F
open MonskyCheck MonskyFast

def zeroList : List Nat := [120610, 120611, 120619, 120626, 120633, 120634, 120635, 120642, 120643, 120651, 120657, 120659, 120682, 120683, 120691, 120714, 120715, 120723, 120730, 120731, 120738, 120739, 120746, 120747, 120754, 120763, 120769, 120770, 120777, 120778, 120779, 120786, 120794, 120795]
def posList : List (Nat × Nat) := [(120601, 2), (120602, 2), (120603, 2), (120605, 3), (120606, 1), (120607, 1), (120613, 1), (120614, 1), (120615, 1), (120617, 2), (120621, 1), (120622, 3), (120623, 1), (120629, 1), (120630, 1), (120631, 1), (120639, 1), (120641, 2), (120646, 3), (120647, 1), (120649, 4), (120653, 3), (120655, 1), (120658, 2), (120661, 1), (120662, 1), (120665, 2), (120667, 2), (120669, 1), (120670, 1), (120671, 1), (120673, 2), (120674, 2), (120677, 1), (120678, 3), (120679, 1), (120685, 1), (120686, 1), (120689, 2), (120693, 1), (120694, 3), (120695, 3), (120697, 4), (120698, 2), (120701, 3), (120702, 1), (120703, 1), (120705, 2), (120706, 2), (120707, 2), (120709, 1), (120710, 1), (120711, 1), (120713, 2), (120718, 1), (120719, 1), (120721, 2), (120722, 2), (120727, 1), (120729, 2), (120733, 3), (120734, 3), (120737, 2), (120741, 1), (120742, 3), (120743, 3), (120745, 2), (120749, 1), (120751, 1), (120755, 2), (120757, 1), (120759, 1), (120761, 2), (120765, 1), (120766, 1), (120767, 1), (120773, 1), (120774, 1), (120781, 3), (120782, 1), (120783, 1), (120790, 1), (120791, 1), (120793, 2), (120797, 3), (120799, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero604F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos604F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck604F

#print axioms MonskyCheck604F.sel_zero604F
#print axioms MonskyCheck604F.sel_pos604F
