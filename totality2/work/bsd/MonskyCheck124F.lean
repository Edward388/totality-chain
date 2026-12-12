/-
  bsd/MonskyCheck124F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 24601 ≤ n ≤ 24800, the lists of
  bsd/MonskyCheck124, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero124F   s₂(n) = 0 for every n in zeroList
    sel_pos124F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck124F
open MonskyCheck MonskyFast

def zeroList : List Nat := [24602, 24603, 24609, 24611, 24618, 24619, 24635, 24657, 24659, 24666, 24667, 24673, 24681, 24683, 24691, 24698, 24706, 24707, 24715, 24721, 24729, 24730, 24731, 24738, 24739, 24746, 24747, 24761, 24763, 24770, 24779, 24787]
def posList : List (Nat × Nat) := [(24601, 2), (24605, 1), (24607, 1), (24610, 2), (24613, 1), (24614, 1), (24617, 2), (24621, 1), (24622, 1), (24623, 1), (24626, 2), (24627, 2), (24629, 1), (24630, 1), (24631, 1), (24634, 2), (24637, 1), (24638, 1), (24639, 1), (24641, 2), (24643, 2), (24645, 1), (24646, 1), (24653, 3), (24654, 1), (24655, 1), (24658, 2), (24661, 1), (24662, 3), (24663, 1), (24665, 2), (24670, 1), (24671, 1), (24677, 1), (24679, 1), (24682, 2), (24685, 1), (24686, 1), (24689, 2), (24690, 2), (24693, 1), (24694, 1), (24695, 3), (24697, 2), (24699, 2), (24701, 3), (24702, 1), (24703, 3), (24709, 1), (24710, 1), (24711, 1), (24713, 2), (24717, 1), (24718, 3), (24719, 1), (24722, 2), (24726, 1), (24727, 3), (24733, 1), (24734, 1), (24735, 1), (24737, 2), (24742, 3), (24743, 1), (24749, 1), (24751, 1), (24753, 2), (24754, 2), (24755, 2), (24757, 1), (24758, 1), (24762, 2), (24765, 1), (24766, 1), (24767, 1), (24769, 2), (24771, 2), (24773, 1), (24774, 3), (24778, 2), (24781, 1), (24782, 1), (24783, 1), (24785, 2), (24789, 1), (24790, 1), (24791, 1), (24793, 2), (24797, 3), (24798, 1), (24799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero124F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos124F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck124F

#print axioms MonskyCheck124F.sel_zero124F
#print axioms MonskyCheck124F.sel_pos124F
