/-
  bsd/MonskyCheck469F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 93601 ≤ n ≤ 93800, the lists of
  bsd/MonskyCheck469, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero469F   s₂(n) = 0 for every n in zeroList
    sel_pos469F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck469F
open MonskyCheck MonskyFast

def zeroList : List Nat := [93603, 93611, 93617, 93635, 93642, 93643, 93651, 93657, 93658, 93659, 93665, 93673, 93674, 93683, 93689, 93691, 93697, 93698, 93705, 93706, 93707, 93714, 93715, 93722, 93723, 93730, 93731, 93738, 93739, 93746, 93754, 93755, 93763, 93770, 93777, 93779, 93787]
def posList : List (Nat × Nat) := [(93601, 2), (93602, 4), (93605, 1), (93606, 3), (93607, 1), (93610, 2), (93613, 1), (93614, 1), (93619, 2), (93621, 1), (93622, 1), (93623, 1), (93629, 1), (93630, 3), (93631, 1), (93634, 2), (93637, 1), (93638, 1), (93641, 2), (93646, 3), (93647, 1), (93649, 2), (93653, 1), (93655, 1), (93661, 3), (93662, 1), (93666, 2), (93667, 2), (93669, 1), (93670, 1), (93671, 1), (93677, 1), (93678, 1), (93679, 3), (93682, 2), (93685, 1), (93686, 1), (93687, 1), (93693, 1), (93694, 3), (93695, 1), (93701, 1), (93702, 1), (93703, 1), (93709, 1), (93710, 1), (93711, 1), (93713, 2), (93718, 1), (93719, 1), (93721, 2), (93727, 1), (93729, 2), (93733, 1), (93734, 1), (93741, 1), (93742, 1), (93743, 1), (93745, 2), (93747, 2), (93749, 1), (93751, 1), (93757, 1), (93758, 1), (93759, 1), (93761, 2), (93765, 1), (93766, 1), (93767, 3), (93769, 2), (93773, 1), (93774, 1), (93778, 2), (93781, 1), (93782, 1), (93783, 1), (93785, 2), (93790, 1), (93791, 3), (93793, 2), (93794, 2), (93797, 1), (93799, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero469F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos469F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck469F

#print axioms MonskyCheck469F.sel_zero469F
#print axioms MonskyCheck469F.sel_pos469F
