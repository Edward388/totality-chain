/-
  bsd/MonskyCheck204F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 40601 ≤ n ≤ 40800, the lists of
  bsd/MonskyCheck204, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero204F   s₂(n) = 0 for every n in zeroList
    sel_pos204F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck204F
open MonskyCheck MonskyFast

def zeroList : List Nat := [40601, 40602, 40627, 40633, 40641, 40658, 40659, 40666, 40674, 40682, 40690, 40691, 40699, 40705, 40714, 40715, 40721, 40722, 40730, 40731, 40739, 40753, 40755, 40762, 40763, 40769, 40771, 40778, 40787, 40794]
def posList : List (Nat × Nat) := [(40603, 2), (40605, 1), (40606, 3), (40607, 1), (40609, 2), (40610, 2), (40611, 2), (40613, 3), (40614, 1), (40615, 1), (40618, 2), (40619, 2), (40622, 1), (40623, 1), (40629, 1), (40630, 1), (40631, 1), (40634, 2), (40637, 1), (40638, 1), (40639, 1), (40642, 2), (40643, 2), (40645, 1), (40646, 1), (40647, 1), (40649, 2), (40651, 2), (40654, 1), (40655, 1), (40657, 2), (40661, 3), (40663, 1), (40665, 2), (40667, 2), (40669, 1), (40673, 2), (40677, 1), (40679, 1), (40681, 4), (40683, 2), (40685, 1), (40686, 1), (40687, 1), (40693, 1), (40694, 1), (40695, 1), (40697, 2), (40701, 1), (40702, 1), (40703, 1), (40706, 2), (40709, 1), (40710, 3), (40711, 1), (40713, 2), (40717, 1), (40718, 1), (40723, 2), (40726, 1), (40727, 1), (40735, 1), (40737, 2), (40738, 2), (40741, 1), (40742, 1), (40745, 4), (40746, 2), (40747, 2), (40751, 1), (40754, 2), (40757, 1), (40758, 3), (40759, 1), (40765, 1), (40766, 1), (40767, 1), (40773, 1), (40774, 1), (40781, 3), (40782, 1), (40783, 3), (40785, 2), (40786, 2), (40789, 1), (40790, 1), (40791, 1), (40795, 2), (40798, 1), (40799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero204F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos204F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck204F

#print axioms MonskyCheck204F.sel_zero204F
#print axioms MonskyCheck204F.sel_pos204F
