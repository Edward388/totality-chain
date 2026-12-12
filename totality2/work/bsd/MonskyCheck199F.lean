/-
  bsd/MonskyCheck199F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 39601 ≤ n ≤ 39800, the lists of
  bsd/MonskyCheck199, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero199F   s₂(n) = 0 for every n in zeroList
    sel_pos199F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck199F
open MonskyCheck MonskyFast

def zeroList : List Nat := [39603, 39610, 39611, 39619, 39626, 39633, 39634, 39635, 39642, 39651, 39657, 39658, 39659, 39666, 39667, 39683, 39689, 39691, 39705, 39706, 39707, 39714, 39721, 39722, 39723, 39729, 39731, 39738, 39763, 39770, 39777, 39779, 39786, 39794, 39795]
def posList : List (Nat × Nat) := [(39602, 2), (39606, 1), (39607, 1), (39613, 1), (39614, 1), (39615, 1), (39617, 2), (39621, 1), (39622, 1), (39623, 1), (39629, 1), (39630, 3), (39631, 1), (39637, 1), (39638, 1), (39639, 3), (39643, 2), (39646, 1), (39647, 1), (39649, 2), (39653, 1), (39655, 1), (39661, 3), (39662, 1), (39665, 2), (39669, 1), (39670, 1), (39671, 1), (39673, 2), (39674, 2), (39677, 1), (39678, 1), (39679, 1), (39682, 2), (39685, 1), (39686, 1), (39687, 1), (39693, 1), (39694, 3), (39695, 1), (39697, 2), (39698, 2), (39702, 1), (39703, 1), (39709, 1), (39711, 1), (39713, 2), (39718, 1), (39719, 1), (39727, 1), (39730, 2), (39733, 1), (39734, 1), (39737, 2), (39741, 1), (39742, 1), (39743, 1), (39745, 2), (39746, 2), (39747, 2), (39749, 1), (39751, 1), (39754, 2), (39755, 2), (39757, 1), (39758, 1), (39759, 3), (39761, 2), (39765, 1), (39766, 1), (39767, 1), (39769, 2), (39773, 1), (39774, 1), (39778, 2), (39781, 1), (39782, 1), (39783, 1), (39785, 2), (39787, 2), (39790, 1), (39791, 1), (39793, 2), (39797, 1), (39799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero199F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos199F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck199F

#print axioms MonskyCheck199F.sel_zero199F
#print axioms MonskyCheck199F.sel_pos199F
