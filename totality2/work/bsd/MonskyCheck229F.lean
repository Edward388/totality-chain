/-
  bsd/MonskyCheck229F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 45601 ≤ n ≤ 45800, the lists of
  bsd/MonskyCheck229, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero229F   s₂(n) = 0 for every n in zeroList
    sel_pos229F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck229F
open MonskyCheck MonskyFast

def zeroList : List Nat := [45609, 45611, 45618, 45633, 45635, 45659, 45667, 45674, 45681, 45683, 45689, 45690, 45691, 45699, 45706, 45707, 45722, 45745, 45753, 45754, 45761, 45762, 45763, 45777, 45779, 45786, 45793]
def posList : List (Nat × Nat) := [(45601, 2), (45605, 1), (45606, 1), (45607, 1), (45610, 2), (45613, 1), (45614, 1), (45615, 1), (45622, 1), (45623, 1), (45626, 2), (45627, 2), (45629, 1), (45631, 1), (45634, 2), (45637, 1), (45638, 3), (45641, 2), (45642, 2), (45643, 2), (45645, 1), (45646, 1), (45647, 3), (45649, 2), (45651, 2), (45653, 1), (45654, 1), (45655, 1), (45658, 2), (45661, 1), (45663, 1), (45665, 2), (45669, 1), (45670, 1), (45671, 1), (45673, 2), (45677, 1), (45678, 1), (45679, 3), (45682, 2), (45685, 1), (45686, 1), (45687, 1), (45694, 1), (45695, 3), (45697, 2), (45698, 2), (45701, 1), (45703, 1), (45705, 2), (45709, 1), (45710, 1), (45713, 2), (45714, 2), (45715, 2), (45718, 1), (45719, 1), (45721, 2), (45723, 2), (45726, 1), (45727, 1), (45730, 2), (45731, 2), (45733, 1), (45734, 1), (45735, 3), (45737, 2), (45739, 2), (45741, 1), (45742, 1), (45743, 1), (45746, 4), (45749, 1), (45751, 1), (45755, 2), (45757, 1), (45758, 3), (45759, 1), (45767, 1), (45769, 2), (45770, 2), (45771, 2), (45773, 1), (45778, 2), (45781, 1), (45782, 1), (45785, 2), (45787, 2), (45789, 1), (45790, 1), (45791, 1), (45794, 2), (45795, 2), (45797, 3), (45798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero229F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos229F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck229F

#print axioms MonskyCheck229F.sel_zero229F
#print axioms MonskyCheck229F.sel_pos229F
