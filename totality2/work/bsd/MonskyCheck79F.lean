/-
  bsd/MonskyCheck79F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 15601 ≤ n ≤ 15800, the lists of
  bsd/MonskyCheck79, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero79F   s₂(n) = 0 for every n in zeroList
    sel_pos79F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck79F
open MonskyCheck MonskyFast

def zeroList : List Nat := [15602, 15603, 15611, 15618, 15619, 15643, 15657, 15658, 15666, 15667, 15681, 15683, 15690, 15691, 15697, 15706, 15713, 15722, 15731, 15739, 15745, 15754, 15755, 15779, 15787, 15794]
def posList : List (Nat × Nat) := [(15601, 2), (15605, 3), (15607, 1), (15610, 2), (15613, 1), (15614, 1), (15617, 2), (15621, 1), (15622, 1), (15623, 3), (15626, 2), (15627, 2), (15629, 1), (15630, 1), (15634, 2), (15635, 2), (15637, 1), (15638, 1), (15639, 1), (15641, 2), (15645, 1), (15646, 1), (15647, 1), (15649, 2), (15653, 1), (15654, 1), (15655, 3), (15659, 2), (15661, 1), (15662, 1), (15663, 1), (15665, 2), (15670, 1), (15671, 1), (15673, 2), (15674, 2), (15677, 3), (15679, 1), (15682, 2), (15685, 1), (15686, 1), (15689, 2), (15693, 1), (15694, 1), (15695, 1), (15698, 2), (15699, 2), (15701, 1), (15702, 3), (15703, 1), (15707, 2), (15709, 1), (15710, 1), (15711, 1), (15715, 2), (15718, 1), (15719, 1), (15721, 2), (15726, 1), (15727, 1), (15733, 1), (15734, 1), (15735, 1), (15737, 2), (15738, 2), (15742, 3), (15743, 1), (15746, 2), (15747, 2), (15749, 1), (15751, 1), (15753, 2), (15757, 1), (15758, 1), (15761, 2), (15762, 2), (15763, 2), (15765, 1), (15766, 1), (15767, 1), (15769, 2), (15770, 2), (15771, 2), (15773, 1), (15774, 1), (15781, 1), (15782, 1), (15783, 1), (15785, 2), (15789, 1), (15790, 1), (15791, 1), (15793, 2), (15797, 1), (15798, 1), (15799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero79F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos79F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck79F

#print axioms MonskyCheck79F.sel_zero79F
#print axioms MonskyCheck79F.sel_pos79F
