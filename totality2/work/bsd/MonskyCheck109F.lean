/-
  bsd/MonskyCheck109F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 21601 ≤ n ≤ 21800, the lists of
  bsd/MonskyCheck109, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero109F   s₂(n) = 0 for every n in zeroList
    sel_pos109F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck109F
open MonskyCheck MonskyFast

def zeroList : List Nat := [21603, 21611, 21626, 21633, 21634, 21635, 21642, 21643, 21651, 21657, 21665, 21666, 21667, 21674, 21682, 21683, 21691, 21698, 21705, 21706, 21722, 21723, 21729, 21730, 21739, 21746, 21747, 21769, 21779, 21786, 21787, 21793, 21795]
def posList : List (Nat × Nat) := [(21601, 2), (21602, 2), (21605, 3), (21606, 1), (21607, 1), (21610, 2), (21613, 1), (21614, 1), (21615, 1), (21617, 2), (21619, 2), (21621, 1), (21622, 1), (21623, 3), (21629, 1), (21630, 1), (21631, 1), (21637, 1), (21638, 1), (21639, 1), (21641, 2), (21646, 1), (21647, 1), (21649, 2), (21653, 1), (21655, 1), (21661, 1), (21662, 1), (21669, 1), (21670, 1), (21671, 1), (21673, 2), (21677, 3), (21678, 1), (21679, 1), (21685, 1), (21686, 1), (21687, 1), (21693, 3), (21694, 1), (21695, 1), (21697, 2), (21701, 1), (21702, 1), (21703, 1), (21709, 3), (21710, 1), (21711, 1), (21713, 2), (21714, 2), (21715, 2), (21718, 1), (21719, 1), (21721, 2), (21727, 1), (21731, 2), (21733, 1), (21734, 1), (21737, 2), (21738, 2), (21741, 1), (21742, 1), (21743, 3), (21745, 2), (21749, 1), (21751, 1), (21754, 2), (21755, 2), (21757, 1), (21758, 1), (21759, 1), (21761, 2), (21763, 2), (21765, 1), (21766, 1), (21767, 1), (21770, 2), (21773, 1), (21774, 1), (21777, 2), (21778, 2), (21781, 1), (21782, 1), (21783, 1), (21785, 2), (21790, 1), (21791, 1), (21794, 2), (21797, 1), (21799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero109F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos109F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck109F

#print axioms MonskyCheck109F.sel_zero109F
#print axioms MonskyCheck109F.sel_pos109F
