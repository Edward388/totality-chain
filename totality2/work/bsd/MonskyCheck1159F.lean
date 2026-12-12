/-
  bsd/MonskyCheck1159F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 231601 ≤ n ≤ 231800, the lists of
  bsd/MonskyCheck1159, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1159F   s₂(n) = 0 for every n in zeroList
    sel_pos1159F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1159F
open MonskyCheck MonskyFast

def zeroList : List Nat := [231603, 231611, 231618, 231626, 231627, 231634, 231635, 231641, 231643, 231649, 231657, 231658, 231659, 231665, 231666, 231667, 231673, 231674, 231682, 231689, 231690, 231691, 231706, 231713, 231722, 231729, 231730, 231737, 231739, 231747, 231754, 231763, 231779, 231787]
def posList : List (Nat × Nat) := [(231602, 4), (231605, 1), (231607, 1), (231609, 2), (231610, 2), (231613, 1), (231614, 1), (231617, 2), (231619, 2), (231621, 1), (231622, 1), (231629, 1), (231630, 1), (231631, 1), (231637, 1), (231638, 1), (231639, 1), (231645, 1), (231646, 1), (231647, 1), (231653, 1), (231654, 1), (231655, 1), (231661, 1), (231662, 1), (231663, 1), (231670, 1), (231671, 1), (231677, 1), (231679, 3), (231681, 2), (231683, 2), (231685, 1), (231686, 1), (231693, 1), (231694, 1), (231695, 1), (231697, 2), (231698, 2), (231701, 1), (231703, 3), (231707, 2), (231709, 1), (231710, 3), (231711, 1), (231717, 1), (231718, 1), (231719, 1), (231726, 1), (231727, 1), (231731, 2), (231733, 3), (231734, 1), (231735, 1), (231738, 2), (231742, 1), (231743, 1), (231745, 2), (231746, 2), (231749, 1), (231751, 1), (231753, 2), (231755, 2), (231757, 1), (231758, 1), (231761, 4), (231765, 1), (231766, 1), (231767, 1), (231769, 2), (231771, 2), (231773, 3), (231774, 1), (231781, 1), (231782, 1), (231783, 1), (231785, 2), (231789, 1), (231790, 1), (231791, 1), (231793, 4), (231794, 2), (231797, 1), (231798, 1), (231799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1159F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1159F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1159F

#print axioms MonskyCheck1159F.sel_zero1159F
#print axioms MonskyCheck1159F.sel_pos1159F
