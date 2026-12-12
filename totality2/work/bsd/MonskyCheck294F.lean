/-
  bsd/MonskyCheck294F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 58601 ≤ n ≤ 58800, the lists of
  bsd/MonskyCheck294, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero294F   s₂(n) = 0 for every n in zeroList
    sel_pos294F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck294F
open MonskyCheck MonskyFast

def zeroList : List Nat := [58603, 58609, 58610, 58627, 58634, 58641, 58642, 58658, 58659, 58666, 58681, 58690, 58699, 58706, 58713, 58714, 58715, 58722, 58723, 58731, 58738, 58739, 58747, 58754, 58755, 58762, 58763, 58771, 58778, 58787, 58794]
def posList : List (Nat × Nat) := [(58601, 2), (58602, 2), (58605, 1), (58606, 1), (58607, 1), (58611, 2), (58613, 1), (58614, 3), (58615, 1), (58618, 2), (58622, 1), (58623, 1), (58629, 1), (58630, 1), (58631, 1), (58633, 4), (58637, 1), (58638, 1), (58639, 1), (58645, 1), (58646, 1), (58647, 1), (58649, 2), (58651, 2), (58654, 1), (58655, 1), (58657, 2), (58661, 1), (58663, 1), (58665, 2), (58669, 1), (58670, 1), (58673, 2), (58674, 2), (58677, 1), (58678, 1), (58679, 1), (58682, 2), (58683, 2), (58686, 1), (58687, 1), (58691, 2), (58693, 1), (58694, 1), (58695, 3), (58697, 2), (58701, 1), (58703, 3), (58705, 2), (58709, 1), (58710, 1), (58711, 1), (58717, 1), (58718, 1), (58721, 2), (58726, 1), (58727, 1), (58729, 2), (58730, 2), (58733, 1), (58735, 1), (58737, 2), (58741, 1), (58742, 1), (58745, 2), (58746, 2), (58749, 1), (58753, 4), (58757, 1), (58758, 1), (58759, 1), (58765, 1), (58766, 1), (58767, 1), (58769, 2), (58773, 1), (58774, 1), (58777, 2), (58781, 1), (58782, 3), (58783, 1), (58785, 2), (58786, 2), (58789, 1), (58790, 1), (58791, 1), (58793, 2), (58795, 2), (58798, 1), (58799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero294F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos294F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck294F

#print axioms MonskyCheck294F.sel_zero294F
#print axioms MonskyCheck294F.sel_pos294F
