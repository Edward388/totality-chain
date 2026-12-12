/-
  bsd/MonskyCheck379F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 75601 ≤ n ≤ 75800, the lists of
  bsd/MonskyCheck379, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero379F   s₂(n) = 0 for every n in zeroList
    sel_pos379F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck379F
open MonskyCheck MonskyFast

def zeroList : List Nat := [75611, 75619, 75626, 75633, 75634, 75635, 75643, 75649, 75651, 75657, 75658, 75659, 75666, 75667, 75674, 75683, 75691, 75697, 75706, 75707, 75713, 75714, 75715, 75722, 75723, 75729, 75730, 75731, 75738, 75739, 75763, 75770, 75785, 75786, 75787, 75795]
def posList : List (Nat × Nat) := [(75601, 2), (75602, 2), (75603, 2), (75605, 3), (75606, 3), (75610, 2), (75613, 1), (75614, 1), (75617, 2), (75621, 1), (75622, 1), (75623, 1), (75629, 1), (75630, 3), (75631, 1), (75637, 1), (75638, 3), (75639, 1), (75641, 2), (75642, 2), (75646, 1), (75653, 1), (75655, 1), (75661, 3), (75662, 1), (75665, 2), (75669, 1), (75670, 1), (75671, 1), (75673, 2), (75677, 1), (75678, 1), (75679, 1), (75682, 2), (75685, 1), (75686, 1), (75687, 1), (75689, 2), (75693, 1), (75694, 1), (75695, 1), (75698, 2), (75701, 1), (75702, 1), (75703, 1), (75709, 1), (75710, 1), (75711, 1), (75719, 3), (75721, 2), (75727, 3), (75733, 1), (75734, 3), (75737, 2), (75741, 1), (75742, 1), (75743, 1), (75745, 2), (75747, 2), (75749, 1), (75751, 1), (75755, 2), (75757, 1), (75758, 1), (75759, 1), (75761, 2), (75765, 1), (75766, 3), (75767, 1), (75769, 2), (75773, 1), (75774, 3), (75777, 2), (75778, 2), (75781, 1), (75782, 1), (75783, 1), (75790, 1), (75791, 1), (75793, 2), (75794, 2), (75797, 1), (75799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero379F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos379F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck379F

#print axioms MonskyCheck379F.sel_zero379F
#print axioms MonskyCheck379F.sel_pos379F
