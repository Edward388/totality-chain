/-
  bsd/MonskyCheck244F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 48601 ≤ n ≤ 48800, the lists of
  bsd/MonskyCheck244, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero244F   s₂(n) = 0 for every n in zeroList
    sel_pos244F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck244F
open MonskyCheck MonskyFast

def zeroList : List Nat := [48602, 48603, 48610, 48611, 48619, 48634, 48635, 48643, 48651, 48659, 48682, 48683, 48697, 48707, 48715, 48721, 48723, 48729, 48731, 48738, 48746, 48754, 48770, 48779, 48785, 48787, 48793, 48794, 48795]
def posList : List (Nat × Nat) := [(48601, 2), (48605, 3), (48606, 1), (48607, 1), (48613, 1), (48614, 1), (48615, 1), (48617, 2), (48621, 1), (48622, 3), (48623, 1), (48626, 2), (48629, 1), (48630, 1), (48631, 1), (48633, 2), (48637, 1), (48638, 1), (48639, 1), (48641, 2), (48646, 1), (48647, 1), (48649, 2), (48653, 1), (48655, 1), (48658, 2), (48661, 1), (48662, 1), (48665, 2), (48666, 2), (48667, 2), (48669, 1), (48670, 1), (48671, 1), (48673, 2), (48674, 2), (48677, 1), (48678, 1), (48679, 1), (48685, 1), (48686, 1), (48687, 1), (48689, 2), (48691, 2), (48693, 1), (48694, 1), (48695, 1), (48698, 2), (48701, 1), (48702, 1), (48703, 1), (48705, 2), (48709, 1), (48710, 1), (48711, 3), (48713, 2), (48714, 2), (48718, 1), (48719, 1), (48722, 2), (48727, 1), (48730, 2), (48733, 1), (48737, 2), (48739, 2), (48741, 1), (48742, 1), (48743, 3), (48745, 2), (48747, 2), (48751, 1), (48757, 1), (48758, 1), (48759, 1), (48761, 2), (48765, 1), (48766, 1), (48767, 1), (48769, 2), (48773, 3), (48774, 3), (48777, 2), (48781, 1), (48782, 1), (48783, 1), (48786, 2), (48790, 1), (48791, 3), (48797, 1), (48799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero244F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos244F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck244F

#print axioms MonskyCheck244F.sel_zero244F
#print axioms MonskyCheck244F.sel_pos244F
