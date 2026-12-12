/-
  bsd/MonskyCheck404F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 80601 ≤ n ≤ 80800, the lists of
  bsd/MonskyCheck404, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero404F   s₂(n) = 0 for every n in zeroList
    sel_pos404F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck404F
open MonskyCheck MonskyFast

def zeroList : List Nat := [80603, 80610, 80611, 80617, 80626, 80627, 80634, 80635, 80641, 80642, 80651, 80666, 80673, 80683, 80690, 80691, 80697, 80706, 80714, 80715, 80745, 80746, 80747, 80754, 80763, 80769, 80779, 80795]
def posList : List (Nat × Nat) := [(80601, 2), (80602, 2), (80606, 3), (80607, 1), (80609, 2), (80614, 3), (80615, 1), (80618, 2), (80619, 2), (80621, 1), (80623, 1), (80629, 1), (80630, 1), (80633, 2), (80637, 1), (80638, 1), (80639, 1), (80643, 2), (80646, 3), (80647, 1), (80653, 1), (80655, 1), (80657, 2), (80659, 2), (80661, 1), (80662, 1), (80663, 1), (80665, 2), (80669, 1), (80670, 3), (80671, 1), (80674, 2), (80677, 1), (80678, 1), (80679, 1), (80681, 2), (80682, 2), (80686, 1), (80687, 1), (80689, 2), (80693, 1), (80695, 1), (80698, 2), (80699, 4), (80701, 1), (80702, 1), (80705, 2), (80709, 1), (80710, 1), (80711, 1), (80713, 2), (80717, 1), (80718, 1), (80719, 1), (80722, 2), (80723, 2), (80726, 1), (80727, 1), (80729, 2), (80731, 2), (80733, 1), (80734, 1), (80735, 3), (80737, 2), (80738, 2), (80741, 1), (80742, 1), (80743, 1), (80749, 1), (80751, 1), (80753, 2), (80755, 4), (80758, 1), (80759, 1), (80761, 2), (80762, 2), (80765, 3), (80767, 3), (80770, 2), (80773, 1), (80774, 1), (80777, 2), (80778, 2), (80781, 1), (80783, 1), (80785, 2), (80786, 2), (80787, 2), (80789, 1), (80790, 1), (80791, 1), (80794, 2), (80797, 1), (80798, 3), (80799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero404F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos404F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck404F

#print axioms MonskyCheck404F.sel_zero404F
#print axioms MonskyCheck404F.sel_pos404F
