/-
  bsd/MonskyCheck209F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 41601 ≤ n ≤ 41800, the lists of
  bsd/MonskyCheck209, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero209F   s₂(n) = 0 for every n in zeroList
    sel_pos209F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck209F
open MonskyCheck MonskyFast

def zeroList : List Nat := [41603, 41610, 41611, 41626, 41627, 41642, 41649, 41651, 41659, 41666, 41667, 41673, 41682, 41683, 41690, 41707, 41713, 41721, 41722, 41730, 41731, 41738, 41739, 41747, 41753, 41755, 41770, 41771, 41779, 41786, 41793, 41795]
def posList : List (Nat × Nat) := [(41602, 2), (41605, 1), (41606, 1), (41609, 2), (41613, 1), (41614, 1), (41615, 1), (41617, 2), (41618, 2), (41619, 2), (41621, 1), (41622, 1), (41623, 1), (41629, 1), (41630, 1), (41631, 1), (41633, 2), (41635, 2), (41637, 1), (41638, 1), (41639, 1), (41641, 2), (41645, 3), (41646, 1), (41647, 1), (41653, 1), (41654, 1), (41655, 1), (41657, 2), (41658, 2), (41662, 1), (41663, 1), (41665, 4), (41669, 1), (41671, 1), (41674, 2), (41677, 1), (41678, 1), (41681, 2), (41685, 1), (41686, 1), (41687, 1), (41689, 2), (41691, 2), (41693, 1), (41694, 1), (41695, 1), (41698, 2), (41701, 1), (41702, 1), (41703, 1), (41705, 2), (41709, 1), (41710, 1), (41711, 1), (41714, 2), (41717, 1), (41718, 3), (41719, 1), (41723, 2), (41726, 1), (41727, 1), (41729, 2), (41734, 3), (41735, 1), (41737, 2), (41741, 1), (41746, 2), (41749, 1), (41754, 2), (41757, 1), (41758, 1), (41759, 1), (41761, 2), (41762, 2), (41763, 2), (41765, 1), (41766, 3), (41767, 1), (41773, 1), (41774, 1), (41777, 2), (41781, 1), (41782, 1), (41783, 1), (41785, 2), (41789, 1), (41790, 1), (41794, 2), (41798, 1), (41799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero209F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos209F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck209F

#print axioms MonskyCheck209F.sel_zero209F
#print axioms MonskyCheck209F.sel_pos209F
