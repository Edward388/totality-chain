/-
  bsd/MonskyCheck934F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 186601 ≤ n ≤ 186800, the lists of
  bsd/MonskyCheck934, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero934F   s₂(n) = 0 for every n in zeroList
    sel_pos934F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck934F
open MonskyCheck MonskyFast

def zeroList : List Nat := [186603, 186609, 186610, 186617, 186618, 186619, 186634, 186635, 186643, 186657, 186681, 186683, 186691, 186698, 186707, 186715, 186731, 186738, 186747, 186753, 186762, 186763, 186769, 186770, 186778, 186779, 186794]
def posList : List (Nat × Nat) := [(186601, 2), (186602, 2), (186605, 3), (186607, 1), (186611, 2), (186613, 1), (186614, 1), (186621, 1), (186622, 3), (186623, 3), (186626, 2), (186627, 2), (186629, 1), (186630, 1), (186631, 3), (186638, 1), (186639, 1), (186645, 1), (186646, 1), (186647, 1), (186649, 2), (186653, 1), (186654, 1), (186655, 1), (186658, 2), (186659, 2), (186661, 3), (186662, 1), (186663, 1), (186665, 4), (186666, 2), (186667, 2), (186670, 1), (186671, 1), (186673, 2), (186674, 2), (186677, 1), (186679, 1), (186682, 2), (186685, 1), (186686, 1), (186689, 2), (186693, 1), (186695, 1), (186697, 2), (186699, 2), (186701, 1), (186706, 2), (186709, 1), (186710, 1), (186711, 1), (186713, 2), (186717, 1), (186718, 3), (186719, 1), (186721, 2), (186722, 2), (186726, 1), (186727, 1), (186729, 2), (186730, 2), (186733, 1), (186734, 3), (186735, 1), (186742, 1), (186743, 1), (186746, 2), (186751, 1), (186754, 2), (186755, 4), (186757, 1), (186758, 1), (186761, 2), (186765, 1), (186766, 1), (186767, 3), (186771, 2), (186773, 1), (186774, 1), (186781, 1), (186782, 1), (186783, 1), (186785, 2), (186787, 2), (186789, 1), (186790, 1), (186791, 1), (186793, 2), (186797, 3), (186798, 1), (186799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero934F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos934F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck934F

#print axioms MonskyCheck934F.sel_zero934F
#print axioms MonskyCheck934F.sel_pos934F
