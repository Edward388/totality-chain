/-
  bsd/MonskyCheck319F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 63601 ≤ n ≤ 63800, the lists of
  bsd/MonskyCheck319, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero319F   s₂(n) = 0 for every n in zeroList
    sel_pos319F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck319F
open MonskyCheck MonskyFast

def zeroList : List Nat := [63609, 63611, 63633, 63635, 63659, 63667, 63681, 63683, 63690, 63691, 63705, 63706, 63714, 63715, 63722, 63723, 63730, 63739, 63762, 63769, 63770, 63771, 63777, 63787, 63795]
def posList : List (Nat × Nat) := [(63601, 2), (63605, 3), (63606, 1), (63607, 1), (63610, 2), (63613, 1), (63614, 3), (63615, 1), (63617, 2), (63618, 2), (63619, 2), (63622, 1), (63623, 1), (63626, 2), (63627, 2), (63629, 1), (63631, 1), (63634, 2), (63637, 1), (63638, 1), (63641, 2), (63642, 2), (63643, 2), (63645, 1), (63647, 1), (63649, 2), (63653, 1), (63655, 3), (63658, 2), (63661, 1), (63662, 1), (63663, 1), (63665, 2), (63669, 1), (63670, 1), (63671, 1), (63673, 4), (63674, 2), (63677, 1), (63678, 1), (63679, 1), (63682, 2), (63685, 1), (63686, 1), (63687, 1), (63689, 2), (63694, 1), (63695, 1), (63697, 2), (63698, 2), (63699, 2), (63701, 1), (63703, 1), (63707, 2), (63709, 1), (63710, 1), (63717, 1), (63718, 1), (63719, 1), (63721, 2), (63726, 1), (63727, 1), (63731, 2), (63733, 1), (63734, 3), (63735, 1), (63737, 2), (63741, 1), (63742, 1), (63743, 1), (63745, 2), (63746, 2), (63751, 1), (63753, 2), (63754, 2), (63755, 2), (63757, 1), (63758, 1), (63759, 1), (63761, 2), (63763, 2), (63766, 1), (63773, 1), (63778, 2), (63779, 2), (63781, 1), (63782, 1), (63785, 2), (63786, 2), (63789, 1), (63790, 1), (63791, 1), (63793, 2), (63794, 2), (63797, 1), (63799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero319F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos319F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck319F

#print axioms MonskyCheck319F.sel_zero319F
#print axioms MonskyCheck319F.sel_pos319F
