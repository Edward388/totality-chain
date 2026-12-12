/-
  bsd/MonskyCheck784F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 156601 ≤ n ≤ 156800, the lists of
  bsd/MonskyCheck784, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero784F   s₂(n) = 0 for every n in zeroList
    sel_pos784F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck784F
open MonskyCheck MonskyFast

def zeroList : List Nat := [156602, 156610, 156611, 156617, 156619, 156634, 156635, 156642, 156649, 156651, 156657, 156658, 156659, 156673, 156682, 156683, 156691, 156698, 156705, 156707, 156713, 156714, 156715, 156729, 156731, 156738, 156745, 156746, 156754, 156755, 156761, 156763, 156770, 156777, 156778, 156786, 156793, 156795]
def posList : List (Nat × Nat) := [(156601, 2), (156603, 2), (156605, 3), (156606, 1), (156607, 1), (156613, 1), (156614, 1), (156615, 3), (156621, 1), (156622, 1), (156623, 1), (156626, 2), (156629, 1), (156630, 1), (156631, 1), (156633, 2), (156637, 1), (156639, 1), (156641, 2), (156646, 1), (156647, 1), (156655, 1), (156661, 3), (156662, 3), (156665, 2), (156666, 2), (156667, 2), (156669, 1), (156670, 1), (156671, 1), (156677, 1), (156678, 3), (156679, 1), (156685, 1), (156686, 1), (156687, 1), (156689, 2), (156693, 1), (156694, 1), (156697, 2), (156701, 3), (156703, 1), (156706, 2), (156709, 1), (156710, 1), (156711, 1), (156718, 1), (156719, 1), (156721, 2), (156722, 2), (156723, 2), (156727, 1), (156730, 2), (156733, 1), (156734, 1), (156737, 2), (156739, 2), (156741, 1), (156742, 1), (156743, 3), (156747, 2), (156749, 1), (156757, 1), (156758, 1), (156759, 1), (156765, 1), (156766, 1), (156767, 1), (156769, 2), (156773, 1), (156774, 1), (156779, 2), (156781, 1), (156782, 1), (156783, 1), (156785, 2), (156787, 2), (156790, 1), (156791, 1), (156794, 2), (156797, 1), (156799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero784F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos784F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck784F

#print axioms MonskyCheck784F.sel_zero784F
#print axioms MonskyCheck784F.sel_pos784F
