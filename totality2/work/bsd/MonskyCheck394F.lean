/-
  bsd/MonskyCheck394F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 78601 ≤ n ≤ 78800, the lists of
  bsd/MonskyCheck394, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero394F   s₂(n) = 0 for every n in zeroList
    sel_pos394F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck394F
open MonskyCheck MonskyFast

def zeroList : List Nat := [78601, 78602, 78609, 78611, 78617, 78619, 78634, 78635, 78641, 78643, 78658, 78659, 78674, 78681, 78682, 78690, 78691, 78707, 78729, 78730, 78738, 78739, 78746, 78747, 78753, 78769, 78770, 78779, 78785, 78787, 78794]
def posList : List (Nat × Nat) := [(78603, 2), (78605, 3), (78607, 1), (78610, 2), (78613, 1), (78614, 1), (78618, 2), (78621, 3), (78622, 1), (78623, 1), (78626, 2), (78627, 2), (78629, 1), (78630, 1), (78631, 3), (78637, 3), (78638, 1), (78639, 1), (78646, 1), (78647, 1), (78649, 2), (78653, 1), (78654, 1), (78655, 1), (78657, 2), (78661, 1), (78662, 1), (78663, 1), (78665, 2), (78666, 2), (78667, 2), (78670, 1), (78671, 3), (78673, 2), (78677, 3), (78679, 1), (78683, 2), (78685, 1), (78686, 1), (78689, 2), (78693, 1), (78695, 1), (78697, 2), (78699, 2), (78701, 1), (78702, 1), (78703, 1), (78706, 2), (78709, 1), (78710, 1), (78711, 1), (78713, 2), (78715, 2), (78717, 1), (78718, 1), (78719, 3), (78721, 2), (78722, 2), (78726, 1), (78727, 1), (78731, 2), (78733, 1), (78734, 1), (78735, 1), (78737, 2), (78742, 1), (78745, 2), (78749, 1), (78751, 1), (78755, 2), (78757, 1), (78758, 1), (78761, 2), (78762, 2), (78763, 2), (78765, 1), (78766, 1), (78767, 1), (78773, 1), (78774, 1), (78778, 2), (78781, 1), (78782, 1), (78783, 1), (78789, 1), (78790, 1), (78791, 1), (78793, 2), (78797, 1), (78798, 1), (78799, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero394F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos394F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck394F

#print axioms MonskyCheck394F.sel_zero394F
#print axioms MonskyCheck394F.sel_pos394F
