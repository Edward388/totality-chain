/-
  bsd/MonskyCheck389F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 77601 ≤ n ≤ 77800, the lists of
  bsd/MonskyCheck389, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero389F   s₂(n) = 0 for every n in zeroList
    sel_pos389F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck389F
open MonskyCheck MonskyFast

def zeroList : List Nat := [77601, 77603, 77611, 77626, 77627, 77635, 77642, 77651, 77659, 77667, 77683, 77690, 77698, 77699, 77707, 77721, 77722, 77723, 77729, 77731, 77737, 77739, 77747, 77762, 77771, 77779, 77785, 77786, 77793]
def posList : List (Nat × Nat) := [(77602, 2), (77605, 1), (77606, 1), (77609, 2), (77610, 2), (77613, 1), (77614, 1), (77617, 2), (77619, 2), (77621, 1), (77622, 1), (77623, 1), (77629, 1), (77630, 1), (77631, 1), (77633, 2), (77637, 3), (77638, 3), (77639, 1), (77641, 2), (77645, 1), (77646, 1), (77647, 1), (77649, 2), (77653, 1), (77654, 3), (77655, 1), (77657, 2), (77662, 1), (77663, 1), (77666, 2), (77669, 1), (77671, 1), (77673, 2), (77674, 2), (77677, 1), (77678, 1), (77681, 2), (77685, 1), (77686, 1), (77687, 1), (77689, 2), (77691, 2), (77693, 1), (77694, 1), (77695, 3), (77701, 1), (77702, 1), (77703, 1), (77705, 2), (77709, 1), (77710, 1), (77711, 1), (77713, 2), (77717, 1), (77718, 1), (77719, 1), (77726, 1), (77727, 3), (77730, 2), (77734, 1), (77735, 1), (77738, 2), (77743, 1), (77745, 2), (77746, 2), (77749, 3), (77753, 2), (77754, 2), (77755, 2), (77757, 1), (77758, 3), (77759, 1), (77761, 2), (77765, 1), (77766, 1), (77767, 1), (77770, 2), (77773, 1), (77774, 1), (77777, 2), (77781, 1), (77782, 1), (77783, 1), (77789, 1), (77790, 1), (77791, 3), (77794, 2), (77795, 2), (77797, 1), (77798, 1), (77799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero389F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos389F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck389F

#print axioms MonskyCheck389F.sel_zero389F
#print axioms MonskyCheck389F.sel_pos389F
