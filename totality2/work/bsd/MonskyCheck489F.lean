/-
  bsd/MonskyCheck489F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 97601 ≤ n ≤ 97800, the lists of
  bsd/MonskyCheck489, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero489F   s₂(n) = 0 for every n in zeroList
    sel_pos489F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck489F
open MonskyCheck MonskyFast

def zeroList : List Nat := [97602, 97603, 97610, 97611, 97617, 97626, 97627, 97642, 97643, 97651, 97658, 97683, 97689, 97691, 97699, 97715, 97737, 97738, 97739, 97747, 97753, 97761, 97770, 97771, 97779, 97787, 97793]
def posList : List (Nat × Nat) := [(97601, 2), (97606, 1), (97607, 1), (97609, 2), (97613, 1), (97615, 1), (97618, 2), (97619, 2), (97621, 1), (97622, 1), (97629, 1), (97630, 1), (97631, 1), (97633, 2), (97634, 2), (97635, 2), (97637, 1), (97638, 3), (97639, 1), (97645, 1), (97646, 1), (97649, 2), (97653, 1), (97654, 1), (97655, 1), (97661, 3), (97662, 1), (97663, 1), (97665, 2), (97666, 2), (97667, 2), (97669, 1), (97670, 1), (97671, 1), (97673, 2), (97674, 2), (97678, 1), (97679, 1), (97681, 2), (97685, 1), (97687, 1), (97690, 2), (97693, 1), (97694, 1), (97697, 2), (97698, 2), (97701, 1), (97702, 1), (97703, 3), (97705, 2), (97707, 2), (97709, 1), (97710, 1), (97711, 1), (97714, 2), (97717, 1), (97718, 1), (97719, 1), (97721, 2), (97723, 2), (97726, 1), (97727, 1), (97729, 2), (97730, 2), (97733, 1), (97734, 1), (97735, 1), (97741, 1), (97742, 1), (97743, 1), (97745, 2), (97746, 2), (97751, 3), (97754, 2), (97757, 1), (97759, 1), (97762, 2), (97763, 2), (97765, 1), (97766, 1), (97769, 2), (97773, 1), (97774, 1), (97777, 2), (97778, 2), (97781, 3), (97782, 1), (97783, 1), (97786, 2), (97789, 1), (97790, 1), (97791, 1), (97795, 2), (97797, 3), (97798, 3), (97799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero489F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos489F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck489F

#print axioms MonskyCheck489F.sel_zero489F
#print axioms MonskyCheck489F.sel_pos489F
