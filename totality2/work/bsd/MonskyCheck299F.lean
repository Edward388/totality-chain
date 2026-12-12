/-
  bsd/MonskyCheck299F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 59601 ≤ n ≤ 59800, the lists of
  bsd/MonskyCheck299, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero299F   s₂(n) = 0 for every n in zeroList
    sel_pos299F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck299F
open MonskyCheck MonskyFast

def zeroList : List Nat := [59601, 59603, 59609, 59610, 59611, 59618, 59626, 59627, 59635, 59641, 59642, 59649, 59651, 59658, 59659, 59667, 59673, 59674, 59683, 59691, 59698, 59699, 59707, 59713, 59721, 59723, 59738, 59739, 59745, 59747, 59755, 59763, 59770, 59771, 59779, 59785, 59793]
def posList : List (Nat × Nat) := [(59602, 4), (59605, 1), (59606, 1), (59613, 1), (59614, 1), (59615, 1), (59617, 2), (59619, 2), (59621, 1), (59622, 1), (59623, 1), (59629, 1), (59630, 3), (59631, 1), (59637, 1), (59638, 1), (59639, 1), (59645, 3), (59646, 1), (59647, 3), (59654, 1), (59655, 1), (59662, 3), (59663, 1), (59665, 2), (59666, 2), (59669, 1), (59671, 1), (59677, 1), (59678, 1), (59681, 2), (59685, 1), (59686, 1), (59687, 3), (59689, 2), (59690, 2), (59693, 1), (59694, 1), (59695, 1), (59701, 1), (59702, 1), (59703, 1), (59705, 2), (59709, 1), (59710, 1), (59714, 2), (59717, 1), (59718, 1), (59719, 1), (59722, 2), (59726, 1), (59727, 1), (59729, 2), (59730, 2), (59734, 1), (59735, 3), (59737, 2), (59741, 1), (59743, 1), (59746, 2), (59749, 3), (59753, 2), (59754, 2), (59757, 1), (59758, 1), (59759, 3), (59761, 2), (59762, 2), (59765, 1), (59766, 1), (59767, 1), (59773, 1), (59781, 1), (59782, 1), (59783, 1), (59786, 2), (59789, 3), (59790, 1), (59791, 1), (59794, 2), (59795, 2), (59797, 1), (59798, 1), (59799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero299F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos299F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck299F

#print axioms MonskyCheck299F.sel_zero299F
#print axioms MonskyCheck299F.sel_pos299F
