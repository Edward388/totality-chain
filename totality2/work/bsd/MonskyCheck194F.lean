/-
  bsd/MonskyCheck194F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 38601 ≤ n ≤ 38800, the lists of
  bsd/MonskyCheck194, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero194F   s₂(n) = 0 for every n in zeroList
    sel_pos194F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck194F
open MonskyCheck MonskyFast

def zeroList : List Nat := [38602, 38603, 38611, 38618, 38634, 38635, 38643, 38651, 38657, 38659, 38665, 38666, 38674, 38697, 38699, 38706, 38707, 38714, 38715, 38721, 38722, 38723, 38730, 38746, 38747, 38753, 38755, 38761, 38762, 38769, 38770, 38778, 38786, 38794]
def posList : List (Nat × Nat) := [(38605, 1), (38606, 1), (38607, 1), (38609, 2), (38613, 1), (38614, 1), (38615, 1), (38621, 1), (38622, 1), (38623, 1), (38626, 2), (38629, 1), (38630, 1), (38631, 1), (38633, 2), (38638, 1), (38639, 1), (38641, 2), (38645, 1), (38647, 1), (38649, 2), (38653, 1), (38654, 1), (38658, 2), (38662, 1), (38667, 2), (38669, 1), (38670, 1), (38671, 1), (38677, 1), (38678, 1), (38679, 1), (38681, 2), (38683, 2), (38685, 1), (38687, 1), (38689, 2), (38690, 2), (38693, 1), (38694, 1), (38695, 3), (38698, 2), (38702, 1), (38703, 1), (38705, 2), (38711, 1), (38713, 2), (38717, 1), (38719, 3), (38729, 2), (38731, 2), (38733, 1), (38734, 1), (38735, 1), (38737, 2), (38738, 2), (38739, 2), (38741, 1), (38742, 1), (38743, 3), (38749, 1), (38751, 1), (38757, 1), (38758, 1), (38765, 1), (38766, 1), (38767, 1), (38771, 2), (38773, 1), (38774, 1), (38777, 2), (38779, 2), (38782, 1), (38783, 1), (38785, 2), (38787, 2), (38789, 1), (38791, 1), (38793, 2), (38795, 2), (38797, 1), (38798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero194F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos194F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck194F

#print axioms MonskyCheck194F.sel_zero194F
#print axioms MonskyCheck194F.sel_pos194F
