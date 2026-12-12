/-
  bsd/MonskyCheck239F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 47601 ≤ n ≤ 47800, the lists of
  bsd/MonskyCheck239, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero239F   s₂(n) = 0 for every n in zeroList
    sel_pos239F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck239F
open MonskyCheck MonskyFast

def zeroList : List Nat := [47611, 47618, 47626, 47633, 47634, 47635, 47641, 47642, 47643, 47659, 47683, 47690, 47699, 47705, 47706, 47721, 47722, 47723, 47729, 47731, 47738, 47762, 47769, 47771, 47778, 47779, 47785, 47786, 47793]
def posList : List (Nat × Nat) := [(47602, 2), (47603, 2), (47605, 3), (47606, 1), (47607, 1), (47609, 2), (47613, 1), (47614, 1), (47615, 3), (47617, 4), (47621, 1), (47622, 1), (47623, 1), (47627, 2), (47629, 1), (47630, 1), (47631, 1), (47638, 1), (47639, 1), (47645, 1), (47647, 1), (47649, 2), (47651, 2), (47653, 1), (47654, 1), (47657, 2), (47661, 1), (47662, 1), (47663, 1), (47665, 2), (47666, 2), (47667, 2), (47669, 3), (47670, 1), (47671, 1), (47678, 3), (47679, 1), (47681, 2), (47686, 3), (47687, 1), (47689, 2), (47693, 1), (47694, 1), (47695, 1), (47697, 2), (47698, 2), (47701, 1), (47702, 1), (47703, 1), (47707, 2), (47710, 1), (47711, 1), (47713, 2), (47714, 2), (47715, 2), (47717, 1), (47719, 1), (47730, 2), (47733, 1), (47734, 1), (47735, 1), (47737, 2), (47739, 2), (47741, 1), (47742, 3), (47743, 1), (47746, 2), (47747, 2), (47749, 1), (47751, 1), (47755, 2), (47757, 1), (47758, 1), (47759, 1), (47761, 2), (47765, 1), (47766, 3), (47767, 1), (47770, 2), (47773, 1), (47774, 1), (47777, 2), (47782, 1), (47783, 1), (47787, 2), (47789, 1), (47791, 1), (47794, 2), (47797, 1), (47798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero239F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos239F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck239F

#print axioms MonskyCheck239F.sel_zero239F
#print axioms MonskyCheck239F.sel_pos239F
