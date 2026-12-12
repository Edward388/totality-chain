/-
  bsd/MonskyCheck424F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 84601 ≤ n ≤ 84800, the lists of
  bsd/MonskyCheck424, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero424F   s₂(n) = 0 for every n in zeroList
    sel_pos424F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck424F
open MonskyCheck MonskyFast

def zeroList : List Nat := [84601, 84610, 84611, 84626, 84633, 84635, 84642, 84657, 84659, 84665, 84666, 84682, 84689, 84691, 84698, 84705, 84707, 84715, 84722, 84730, 84731, 84738, 84746, 84747, 84755, 84763, 84777, 84778, 84779, 84787, 84794, 84795]
def posList : List (Nat × Nat) := [(84602, 2), (84603, 2), (84605, 3), (84606, 1), (84607, 3), (84613, 1), (84614, 1), (84615, 3), (84617, 2), (84619, 2), (84621, 1), (84622, 1), (84629, 1), (84630, 1), (84631, 1), (84634, 2), (84637, 1), (84638, 1), (84639, 1), (84641, 2), (84643, 2), (84646, 1), (84647, 1), (84649, 2), (84651, 2), (84653, 1), (84655, 1), (84658, 2), (84661, 1), (84662, 1), (84667, 2), (84670, 1), (84671, 1), (84673, 2), (84674, 2), (84678, 1), (84679, 3), (84683, 2), (84685, 1), (84686, 3), (84687, 1), (84693, 3), (84694, 3), (84695, 1), (84697, 2), (84701, 1), (84702, 1), (84703, 3), (84706, 4), (84709, 1), (84710, 1), (84711, 1), (84713, 2), (84714, 2), (84718, 1), (84719, 1), (84723, 2), (84727, 1), (84729, 2), (84733, 1), (84734, 1), (84737, 2), (84739, 2), (84741, 3), (84742, 1), (84743, 1), (84745, 2), (84749, 1), (84751, 1), (84754, 2), (84757, 1), (84758, 1), (84759, 1), (84761, 2), (84765, 1), (84766, 1), (84767, 1), (84769, 2), (84773, 1), (84774, 1), (84781, 1), (84782, 1), (84783, 1), (84785, 2), (84786, 2), (84790, 1), (84791, 1), (84793, 2), (84797, 1), (84799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero424F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos424F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck424F

#print axioms MonskyCheck424F.sel_zero424F
#print axioms MonskyCheck424F.sel_pos424F
