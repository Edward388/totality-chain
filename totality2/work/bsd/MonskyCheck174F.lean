/-
  bsd/MonskyCheck174F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 34601 ≤ n ≤ 34800, the lists of
  bsd/MonskyCheck174, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero174F   s₂(n) = 0 for every n in zeroList
    sel_pos174F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck174F
open MonskyCheck MonskyFast

def zeroList : List Nat := [34603, 34610, 34617, 34619, 34626, 34633, 34634, 34635, 34651, 34666, 34667, 34674, 34682, 34690, 34723, 34730, 34737, 34738, 34739, 34746, 34747, 34755, 34761, 34762, 34763, 34770, 34771, 34777, 34778, 34793]
def posList : List (Nat × Nat) := [(34601, 2), (34602, 2), (34607, 1), (34609, 2), (34611, 2), (34613, 1), (34615, 1), (34618, 2), (34621, 1), (34622, 3), (34627, 2), (34629, 1), (34630, 1), (34631, 1), (34637, 1), (34638, 1), (34639, 1), (34642, 2), (34646, 3), (34647, 1), (34649, 2), (34653, 1), (34654, 1), (34655, 3), (34657, 2), (34658, 2), (34661, 1), (34662, 1), (34663, 3), (34665, 2), (34669, 3), (34670, 1), (34671, 1), (34673, 2), (34678, 1), (34679, 1), (34681, 2), (34683, 2), (34685, 1), (34687, 1), (34689, 2), (34691, 2), (34693, 1), (34694, 1), (34697, 4), (34698, 2), (34699, 2), (34701, 1), (34702, 1), (34703, 1), (34705, 2), (34706, 2), (34707, 2), (34709, 3), (34710, 1), (34711, 3), (34714, 2), (34715, 2), (34717, 1), (34718, 1), (34719, 1), (34721, 2), (34726, 1), (34729, 2), (34733, 1), (34734, 1), (34735, 1), (34742, 1), (34743, 1), (34745, 2), (34751, 1), (34753, 2), (34754, 2), (34757, 1), (34759, 1), (34765, 3), (34766, 1), (34769, 2), (34773, 1), (34774, 1), (34779, 2), (34781, 1), (34782, 1), (34783, 1), (34786, 2), (34787, 2), (34789, 1), (34791, 1), (34795, 2), (34797, 1), (34798, 1), (34799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero174F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos174F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck174F

#print axioms MonskyCheck174F.sel_zero174F
#print axioms MonskyCheck174F.sel_pos174F
