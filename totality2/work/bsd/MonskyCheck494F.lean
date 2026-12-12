/-
  bsd/MonskyCheck494F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 98601 ≤ n ≤ 98800, the lists of
  bsd/MonskyCheck494, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero494F   s₂(n) = 0 for every n in zeroList
    sel_pos494F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck494F
open MonskyCheck MonskyFast

def zeroList : List Nat := [98610, 98626, 98627, 98634, 98635, 98643, 98651, 98665, 98666, 98681, 98682, 98690, 98697, 98706, 98715, 98722, 98723, 98731, 98745, 98761, 98762, 98770, 98771, 98778, 98779, 98785, 98787]
def posList : List (Nat × Nat) := [(98601, 2), (98602, 2), (98603, 2), (98605, 1), (98606, 1), (98607, 1), (98609, 2), (98611, 2), (98614, 1), (98617, 4), (98618, 2), (98619, 2), (98621, 1), (98623, 1), (98629, 1), (98630, 3), (98633, 2), (98638, 1), (98639, 1), (98641, 2), (98642, 2), (98645, 3), (98646, 1), (98647, 1), (98653, 1), (98654, 1), (98655, 1), (98657, 2), (98659, 2), (98661, 1), (98662, 1), (98663, 1), (98669, 1), (98670, 1), (98671, 3), (98673, 2), (98674, 2), (98677, 3), (98678, 1), (98679, 3), (98683, 2), (98687, 1), (98689, 2), (98691, 2), (98693, 1), (98695, 1), (98698, 2), (98699, 2), (98701, 1), (98702, 3), (98705, 2), (98707, 2), (98709, 1), (98710, 1), (98711, 1), (98713, 2), (98714, 4), (98717, 1), (98718, 1), (98719, 1), (98726, 1), (98727, 1), (98729, 2), (98733, 1), (98734, 1), (98737, 2), (98738, 2), (98741, 1), (98742, 1), (98743, 1), (98746, 2), (98747, 2), (98749, 1), (98751, 1), (98753, 2), (98754, 2), (98755, 2), (98759, 1), (98763, 2), (98765, 1), (98767, 1), (98769, 2), (98773, 1), (98774, 1), (98777, 4), (98781, 1), (98782, 1), (98783, 1), (98786, 2), (98789, 1), (98790, 1), (98791, 1), (98794, 2), (98795, 2), (98797, 1), (98798, 3), (98799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero494F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos494F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck494F

#print axioms MonskyCheck494F.sel_zero494F
#print axioms MonskyCheck494F.sel_pos494F
