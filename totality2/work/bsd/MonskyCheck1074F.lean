/-
  bsd/MonskyCheck1074F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 214601 ≤ n ≤ 214800, the lists of
  bsd/MonskyCheck1074, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1074F   s₂(n) = 0 for every n in zeroList
    sel_pos1074F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1074F
open MonskyCheck MonskyFast

def zeroList : List Nat := [214601, 214603, 214610, 214611, 214618, 214626, 214642, 214651, 214658, 214665, 214666, 214667, 214681, 214682, 214689, 214690, 214691, 214698, 214699, 214705, 214714, 214715, 214723, 214730, 214737, 214738, 214739, 214746, 214753, 214755, 214762, 214763, 214770, 214771, 214778, 214786, 214787, 214793]
def posList : List (Nat × Nat) := [(214602, 2), (214606, 1), (214607, 1), (214609, 2), (214613, 1), (214615, 1), (214617, 2), (214619, 2), (214621, 1), (214622, 1), (214627, 2), (214629, 1), (214631, 1), (214633, 2), (214634, 2), (214635, 2), (214637, 1), (214638, 1), (214639, 1), (214643, 2), (214645, 3), (214646, 1), (214647, 1), (214649, 2), (214653, 1), (214655, 1), (214657, 2), (214661, 3), (214662, 1), (214663, 1), (214670, 1), (214671, 1), (214673, 2), (214674, 2), (214678, 1), (214679, 3), (214683, 2), (214685, 1), (214687, 1), (214693, 1), (214694, 1), (214697, 2), (214701, 1), (214702, 1), (214703, 1), (214706, 2), (214707, 2), (214709, 1), (214710, 1), (214711, 1), (214717, 1), (214719, 1), (214721, 2), (214726, 1), (214729, 2), (214733, 1), (214734, 1), (214735, 1), (214741, 1), (214742, 1), (214743, 1), (214745, 2), (214747, 2), (214751, 1), (214754, 2), (214757, 1), (214759, 1), (214761, 2), (214765, 1), (214766, 1), (214769, 2), (214773, 1), (214777, 2), (214779, 2), (214781, 1), (214782, 1), (214783, 1), (214789, 1), (214790, 1), (214791, 1), (214797, 1), (214798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1074F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1074F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1074F

#print axioms MonskyCheck1074F.sel_zero1074F
#print axioms MonskyCheck1074F.sel_pos1074F
