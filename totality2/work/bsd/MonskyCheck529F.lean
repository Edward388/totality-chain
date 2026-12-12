/-
  bsd/MonskyCheck529F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 105601 ≤ n ≤ 105800, the lists of
  bsd/MonskyCheck529, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero529F   s₂(n) = 0 for every n in zeroList
    sel_pos529F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck529F
open MonskyCheck MonskyFast

def zeroList : List Nat := [105603, 105609, 105610, 105619, 105626, 105627, 105643, 105657, 105659, 105665, 105667, 105674, 105681, 105682, 105683, 105690, 105691, 105697, 105699, 105715, 105722, 105729, 105730, 105731, 105737, 105738, 105746, 105747, 105753, 105755, 105762, 105787, 105793]
def posList : List (Nat × Nat) := [(105601, 2), (105602, 2), (105605, 3), (105607, 1), (105611, 2), (105613, 1), (105614, 1), (105617, 2), (105618, 2), (105621, 1), (105622, 3), (105623, 3), (105629, 1), (105630, 1), (105631, 1), (105634, 2), (105635, 2), (105637, 1), (105638, 3), (105639, 1), (105641, 2), (105645, 1), (105646, 1), (105647, 1), (105649, 2), (105653, 1), (105654, 1), (105655, 1), (105658, 2), (105661, 1), (105662, 1), (105663, 1), (105666, 2), (105670, 1), (105671, 1), (105673, 2), (105677, 1), (105679, 1), (105685, 1), (105686, 1), (105689, 2), (105694, 1), (105695, 1), (105698, 4), (105701, 1), (105702, 1), (105703, 1), (105706, 2), (105707, 2), (105709, 1), (105711, 1), (105713, 2), (105717, 1), (105718, 1), (105719, 1), (105721, 2), (105726, 1), (105727, 1), (105733, 1), (105734, 1), (105735, 3), (105739, 2), (105743, 1), (105745, 2), (105749, 1), (105751, 1), (105757, 3), (105758, 1), (105761, 2), (105763, 2), (105765, 1), (105766, 1), (105767, 1), (105769, 2), (105770, 2), (105771, 2), (105778, 2), (105779, 2), (105781, 3), (105782, 1), (105783, 1), (105785, 2), (105789, 1), (105790, 1), (105797, 1), (105798, 1), (105799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero529F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos529F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck529F

#print axioms MonskyCheck529F.sel_zero529F
#print axioms MonskyCheck529F.sel_pos529F
