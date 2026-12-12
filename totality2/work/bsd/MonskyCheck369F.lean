/-
  bsd/MonskyCheck369F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 73601 ≤ n ≤ 73800, the lists of
  bsd/MonskyCheck369, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero369F   s₂(n) = 0 for every n in zeroList
    sel_pos369F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck369F
open MonskyCheck MonskyFast

def zeroList : List Nat := [73601, 73603, 73610, 73617, 73626, 73627, 73633, 73634, 73641, 73642, 73643, 73651, 73659, 73682, 73691, 73698, 73699, 73706, 73713, 73715, 73722, 73753, 73754, 73761, 73762, 73771, 73778, 73779]
def posList : List (Nat × Nat) := [(73605, 1), (73606, 1), (73607, 1), (73609, 2), (73613, 1), (73614, 1), (73615, 1), (73618, 2), (73619, 2), (73621, 1), (73622, 1), (73623, 1), (73630, 1), (73631, 1), (73635, 2), (73637, 1), (73639, 1), (73645, 1), (73646, 1), (73649, 2), (73653, 1), (73654, 1), (73655, 1), (73657, 2), (73658, 2), (73661, 1), (73662, 1), (73663, 1), (73666, 2), (73667, 2), (73669, 1), (73670, 1), (73671, 1), (73673, 2), (73677, 1), (73678, 1), (73679, 1), (73681, 2), (73685, 1), (73686, 1), (73687, 1), (73690, 2), (73693, 1), (73694, 1), (73697, 2), (73702, 3), (73703, 3), (73705, 2), (73707, 2), (73709, 1), (73711, 1), (73714, 2), (73717, 1), (73718, 1), (73721, 2), (73723, 2), (73726, 3), (73727, 1), (73729, 4), (73730, 2), (73731, 2), (73733, 1), (73734, 3), (73735, 1), (73738, 2), (73739, 2), (73741, 1), (73742, 1), (73743, 1), (73747, 2), (73749, 1), (73751, 1), (73757, 1), (73758, 1), (73759, 1), (73763, 2), (73765, 1), (73766, 3), (73767, 1), (73769, 2), (73770, 2), (73774, 1), (73777, 2), (73781, 1), (73783, 1), (73785, 2), (73786, 2), (73787, 2), (73789, 3), (73790, 1), (73793, 2), (73795, 2), (73797, 1), (73798, 1), (73799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero369F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos369F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck369F

#print axioms MonskyCheck369F.sel_zero369F
#print axioms MonskyCheck369F.sel_pos369F
