/-
  bsd/MonskyCheck409F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 81601 ≤ n ≤ 81800, the lists of
  bsd/MonskyCheck409, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero409F   s₂(n) = 0 for every n in zeroList
    sel_pos409F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck409F
open MonskyCheck MonskyFast

def zeroList : List Nat := [81611, 81619, 81626, 81633, 81635, 81642, 81643, 81651, 81658, 81659, 81667, 81673, 81705, 81706, 81707, 81714, 81722, 81730, 81731, 81754, 81755, 81762, 81763, 81771, 81777, 81785, 81786]
def posList : List (Nat × Nat) := [(81601, 2), (81602, 2), (81605, 1), (81606, 1), (81607, 1), (81609, 2), (81610, 2), (81613, 1), (81614, 1), (81615, 1), (81617, 2), (81618, 2), (81622, 1), (81623, 1), (81629, 1), (81631, 1), (81637, 1), (81638, 1), (81641, 2), (81645, 1), (81646, 1), (81647, 1), (81649, 2), (81653, 1), (81654, 1), (81655, 1), (81661, 1), (81662, 1), (81663, 1), (81665, 2), (81669, 3), (81670, 1), (81671, 1), (81674, 2), (81677, 1), (81678, 1), (81679, 3), (81681, 2), (81682, 2), (81686, 1), (81687, 3), (81689, 2), (81690, 2), (81691, 2), (81694, 1), (81695, 1), (81697, 2), (81698, 2), (81699, 2), (81701, 1), (81703, 1), (81709, 3), (81710, 1), (81713, 4), (81715, 2), (81717, 1), (81718, 1), (81719, 1), (81721, 2), (81723, 2), (81726, 1), (81727, 1), (81734, 1), (81735, 3), (81737, 2), (81739, 2), (81741, 1), (81742, 3), (81743, 1), (81745, 2), (81746, 2), (81749, 1), (81751, 1), (81753, 2), (81757, 1), (81758, 1), (81759, 1), (81761, 2), (81766, 1), (81767, 1), (81769, 2), (81770, 2), (81773, 1), (81778, 2), (81779, 2), (81782, 1), (81789, 1), (81790, 1), (81791, 1), (81793, 2), (81794, 2), (81795, 2), (81797, 1), (81798, 3), (81799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero409F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos409F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck409F

#print axioms MonskyCheck409F.sel_zero409F
#print axioms MonskyCheck409F.sel_pos409F
