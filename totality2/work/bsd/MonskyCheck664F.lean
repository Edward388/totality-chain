/-
  bsd/MonskyCheck664F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 132601 ≤ n ≤ 132800, the lists of
  bsd/MonskyCheck664, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero664F   s₂(n) = 0 for every n in zeroList
    sel_pos664F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck664F
open MonskyCheck MonskyFast

def zeroList : List Nat := [132601, 132602, 132603, 132609, 132610, 132611, 132619, 132626, 132627, 132649, 132657, 132658, 132659, 132666, 132667, 132691, 132698, 132699, 132707, 132715, 132729, 132738, 132739, 132746, 132747, 132753, 132755, 132762, 132763, 132769, 132770, 132778, 132787]
def posList : List (Nat × Nat) := [(132605, 1), (132607, 1), (132614, 1), (132617, 2), (132621, 1), (132622, 3), (132623, 1), (132629, 1), (132630, 1), (132631, 1), (132634, 4), (132635, 2), (132637, 1), (132638, 1), (132639, 1), (132641, 4), (132645, 1), (132646, 1), (132647, 1), (132653, 1), (132654, 1), (132655, 1), (132661, 1), (132662, 3), (132663, 1), (132670, 1), (132671, 1), (132673, 2), (132674, 2), (132677, 1), (132679, 1), (132681, 2), (132682, 2), (132683, 2), (132685, 1), (132686, 1), (132689, 2), (132690, 2), (132693, 1), (132694, 1), (132695, 1), (132697, 2), (132701, 1), (132702, 1), (132703, 1), (132706, 2), (132709, 1), (132710, 1), (132711, 1), (132713, 2), (132717, 1), (132718, 1), (132719, 1), (132721, 2), (132722, 2), (132726, 1), (132727, 1), (132730, 2), (132731, 2), (132733, 3), (132734, 1), (132735, 1), (132742, 1), (132743, 1), (132745, 2), (132749, 1), (132751, 1), (132754, 2), (132757, 1), (132758, 3), (132761, 2), (132765, 1), (132766, 1), (132767, 1), (132771, 2), (132773, 1), (132774, 3), (132781, 1), (132782, 1), (132783, 1), (132785, 2), (132789, 1), (132791, 1), (132794, 2), (132797, 1), (132798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero664F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos664F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck664F

#print axioms MonskyCheck664F.sel_zero664F
#print axioms MonskyCheck664F.sel_pos664F
