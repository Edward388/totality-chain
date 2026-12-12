/-
  bsd/MonskyCheck129F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 25601 ≤ n ≤ 25800, the lists of
  bsd/MonskyCheck129, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero129F   s₂(n) = 0 for every n in zeroList
    sel_pos129F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck129F
open MonskyCheck MonskyFast

def zeroList : List Nat := [25602, 25603, 25611, 25617, 25635, 25642, 25643, 25658, 25665, 25667, 25689, 25698, 25699, 25706, 25714, 25723, 25729, 25730, 25737, 25746, 25747, 25753, 25755, 25761, 25762, 25763, 25770, 25771, 25786]
def posList : List (Nat × Nat) := [(25601, 2), (25606, 1), (25607, 1), (25609, 2), (25610, 2), (25613, 1), (25615, 1), (25618, 2), (25619, 2), (25621, 1), (25622, 1), (25626, 2), (25629, 1), (25630, 1), (25633, 2), (25634, 2), (25637, 1), (25638, 3), (25639, 1), (25645, 1), (25646, 1), (25647, 1), (25649, 2), (25651, 2), (25653, 1), (25654, 1), (25655, 1), (25657, 2), (25661, 1), (25662, 1), (25663, 1), (25666, 2), (25669, 1), (25670, 1), (25671, 1), (25673, 2), (25674, 2), (25678, 1), (25679, 1), (25681, 2), (25682, 2), (25683, 2), (25685, 1), (25687, 3), (25690, 2), (25691, 2), (25693, 1), (25694, 1), (25697, 2), (25701, 1), (25702, 1), (25703, 1), (25705, 2), (25707, 2), (25709, 1), (25710, 1), (25711, 1), (25715, 2), (25717, 1), (25718, 3), (25719, 1), (25726, 1), (25727, 1), (25733, 1), (25734, 1), (25735, 1), (25738, 2), (25739, 2), (25741, 1), (25742, 1), (25743, 1), (25745, 2), (25751, 1), (25754, 2), (25757, 1), (25759, 1), (25765, 1), (25766, 1), (25769, 4), (25777, 2), (25778, 2), (25779, 2), (25781, 1), (25782, 3), (25783, 1), (25787, 2), (25789, 1), (25790, 1), (25791, 1), (25793, 2), (25795, 2), (25797, 1), (25798, 1), (25799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero129F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos129F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck129F

#print axioms MonskyCheck129F.sel_zero129F
#print axioms MonskyCheck129F.sel_pos129F
