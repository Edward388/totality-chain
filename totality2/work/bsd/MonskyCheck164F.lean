/-
  bsd/MonskyCheck164F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 32601 ≤ n ≤ 32800, the lists of
  bsd/MonskyCheck164, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero164F   s₂(n) = 0 for every n in zeroList
    sel_pos164F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck164F
open MonskyCheck MonskyFast

def zeroList : List Nat := [32601, 32602, 32603, 32611, 32619, 32626, 32642, 32649, 32658, 32659, 32665, 32666, 32667, 32673, 32681, 32682, 32691, 32698, 32707, 32721, 32723, 32731, 32737, 32747, 32762, 32763, 32771, 32779, 32795]
def posList : List (Nat × Nat) := [(32605, 3), (32606, 3), (32609, 2), (32610, 2), (32613, 1), (32614, 1), (32615, 1), (32618, 2), (32621, 1), (32622, 1), (32623, 3), (32627, 2), (32629, 1), (32630, 1), (32631, 3), (32633, 2), (32635, 2), (32637, 1), (32638, 1), (32639, 1), (32641, 2), (32645, 3), (32646, 1), (32647, 1), (32651, 2), (32653, 1), (32654, 1), (32655, 1), (32662, 1), (32663, 3), (32669, 1), (32671, 1), (32677, 3), (32678, 1), (32685, 1), (32686, 1), (32687, 1), (32689, 2), (32690, 2), (32693, 1), (32694, 3), (32695, 1), (32699, 2), (32701, 1), (32702, 1), (32703, 1), (32705, 2), (32709, 1), (32710, 1), (32711, 3), (32713, 2), (32714, 2), (32717, 1), (32718, 1), (32719, 1), (32722, 2), (32726, 1), (32727, 1), (32729, 2), (32730, 2), (32734, 1), (32735, 1), (32738, 2), (32739, 2), (32741, 1), (32743, 1), (32745, 2), (32746, 2), (32749, 1), (32753, 2), (32754, 2), (32755, 2), (32757, 1), (32758, 3), (32759, 1), (32765, 1), (32766, 1), (32767, 1), (32770, 2), (32773, 3), (32774, 1), (32777, 2), (32782, 1), (32783, 1), (32785, 2), (32789, 1), (32790, 1), (32793, 2), (32794, 2), (32797, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero164F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos164F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck164F

#print axioms MonskyCheck164F.sel_zero164F
#print axioms MonskyCheck164F.sel_pos164F
