/-
  bsd/MonskyCheck429F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 85601 ≤ n ≤ 85800, the lists of
  bsd/MonskyCheck429, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero429F   s₂(n) = 0 for every n in zeroList
    sel_pos429F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck429F
open MonskyCheck MonskyFast

def zeroList : List Nat := [85602, 85609, 85619, 85627, 85633, 85641, 85642, 85643, 85651, 85658, 85667, 85674, 85691, 85706, 85713, 85715, 85730, 85737, 85738, 85747, 85754, 85755, 85763, 85771, 85786, 85787, 85794]
def posList : List (Nat × Nat) := [(85601, 2), (85605, 1), (85606, 1), (85607, 1), (85610, 2), (85611, 2), (85613, 1), (85614, 1), (85615, 1), (85618, 2), (85621, 1), (85622, 1), (85623, 1), (85629, 1), (85630, 1), (85631, 1), (85634, 2), (85637, 3), (85638, 1), (85639, 1), (85645, 1), (85646, 1), (85647, 1), (85649, 4), (85654, 1), (85655, 1), (85657, 2), (85659, 2), (85661, 1), (85663, 1), (85665, 2), (85666, 2), (85669, 1), (85670, 1), (85673, 2), (85677, 1), (85678, 1), (85679, 1), (85681, 2), (85682, 2), (85685, 1), (85686, 3), (85687, 1), (85690, 2), (85693, 1), (85694, 1), (85695, 1), (85699, 2), (85702, 3), (85703, 1), (85705, 2), (85709, 1), (85710, 1), (85711, 1), (85714, 2), (85717, 1), (85718, 1), (85719, 1), (85721, 2), (85722, 2), (85723, 2), (85726, 1), (85727, 1), (85729, 2), (85733, 1), (85735, 1), (85739, 2), (85741, 1), (85742, 1), (85745, 2), (85746, 2), (85749, 1), (85751, 1), (85753, 2), (85757, 1), (85758, 1), (85759, 3), (85762, 4), (85765, 1), (85766, 1), (85767, 1), (85769, 2), (85773, 1), (85774, 1), (85777, 2), (85778, 2), (85781, 1), (85783, 1), (85785, 2), (85790, 1), (85791, 1), (85793, 2), (85795, 2), (85798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero429F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos429F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck429F

#print axioms MonskyCheck429F.sel_zero429F
#print axioms MonskyCheck429F.sel_pos429F
