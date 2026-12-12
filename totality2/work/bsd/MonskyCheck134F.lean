/-
  bsd/MonskyCheck134F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 26601 ≤ n ≤ 26800, the lists of
  bsd/MonskyCheck134, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero134F   s₂(n) = 0 for every n in zeroList
    sel_pos134F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck134F
open MonskyCheck MonskyFast

def zeroList : List Nat := [26601, 26609, 26610, 26611, 26617, 26618, 26627, 26635, 26642, 26643, 26657, 26659, 26666, 26673, 26682, 26683, 26690, 26691, 26698, 26699, 26706, 26707, 26723, 26731, 26738, 26745, 26746, 26747, 26762, 26769, 26770, 26771, 26785, 26786, 26794, 26795]
def posList : List (Nat × Nat) := [(26602, 2), (26603, 2), (26605, 1), (26606, 1), (26614, 1), (26615, 1), (26619, 2), (26621, 1), (26623, 3), (26626, 2), (26629, 1), (26630, 1), (26633, 2), (26634, 4), (26637, 1), (26638, 1), (26639, 1), (26641, 2), (26646, 3), (26647, 1), (26651, 2), (26653, 1), (26654, 1), (26655, 1), (26661, 1), (26662, 1), (26663, 1), (26665, 2), (26669, 1), (26670, 1), (26671, 1), (26674, 2), (26677, 1), (26678, 1), (26679, 1), (26681, 2), (26686, 1), (26687, 1), (26689, 2), (26693, 1), (26695, 1), (26697, 2), (26701, 1), (26709, 1), (26710, 1), (26711, 1), (26713, 2), (26715, 2), (26717, 1), (26718, 3), (26719, 1), (26722, 2), (26726, 1), (26727, 1), (26729, 2), (26733, 1), (26734, 1), (26735, 1), (26737, 2), (26742, 1), (26743, 1), (26749, 1), (26751, 1), (26753, 2), (26755, 2), (26758, 1), (26759, 1), (26761, 2), (26763, 2), (26765, 1), (26767, 1), (26773, 1), (26774, 1), (26777, 2), (26778, 2), (26779, 2), (26781, 1), (26782, 3), (26783, 1), (26787, 2), (26789, 1), (26790, 1), (26791, 3), (26797, 1), (26798, 1), (26799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero134F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos134F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck134F

#print axioms MonskyCheck134F.sel_zero134F
#print axioms MonskyCheck134F.sel_pos134F
