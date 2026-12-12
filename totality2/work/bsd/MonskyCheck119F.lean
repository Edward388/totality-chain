/-
  bsd/MonskyCheck119F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 23601 ≤ n ≤ 23800, the lists of
  bsd/MonskyCheck119, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero119F   s₂(n) = 0 for every n in zeroList
    sel_pos119F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck119F
open MonskyCheck MonskyFast

def zeroList : List Nat := [23601, 23603, 23610, 23611, 23617, 23626, 23627, 23635, 23642, 23649, 23651, 23658, 23659, 23674, 23682, 23683, 23691, 23707, 23721, 23722, 23731, 23738, 23739, 23745, 23747, 23754, 23770, 23777, 23786, 23793]
def posList : List (Nat × Nat) := [(23602, 2), (23605, 3), (23606, 1), (23609, 2), (23613, 1), (23614, 1), (23615, 1), (23619, 2), (23621, 3), (23622, 1), (23623, 1), (23629, 1), (23630, 1), (23631, 1), (23633, 2), (23637, 1), (23638, 1), (23639, 1), (23641, 2), (23645, 3), (23646, 1), (23647, 1), (23653, 3), (23654, 1), (23655, 1), (23657, 2), (23662, 1), (23663, 1), (23665, 2), (23666, 2), (23669, 1), (23671, 1), (23673, 2), (23677, 1), (23678, 1), (23681, 2), (23685, 1), (23686, 1), (23687, 1), (23689, 2), (23690, 2), (23693, 1), (23694, 1), (23695, 1), (23699, 2), (23701, 3), (23702, 1), (23703, 1), (23705, 2), (23709, 3), (23710, 1), (23711, 1), (23713, 2), (23714, 2), (23717, 3), (23718, 3), (23719, 1), (23723, 2), (23726, 1), (23727, 1), (23729, 2), (23730, 2), (23734, 1), (23735, 1), (23737, 2), (23741, 1), (23743, 1), (23746, 2), (23749, 1), (23753, 2), (23755, 2), (23757, 1), (23758, 1), (23759, 1), (23761, 2), (23766, 1), (23767, 1), (23771, 2), (23773, 1), (23774, 1), (23779, 2), (23781, 1), (23782, 1), (23783, 1), (23785, 2), (23789, 1), (23790, 1), (23791, 1), (23794, 2), (23795, 2), (23797, 3), (23798, 1), (23799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero119F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos119F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck119F

#print axioms MonskyCheck119F.sel_zero119F
#print axioms MonskyCheck119F.sel_pos119F
