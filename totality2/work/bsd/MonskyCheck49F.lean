/-
  bsd/MonskyCheck49F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 9601 ≤ n ≤ 9800, the lists of
  bsd/MonskyCheck49, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero49F   s₂(n) = 0 for every n in zeroList
    sel_pos49F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck49F
open MonskyCheck MonskyFast

def zeroList : List Nat := [9609, 9617, 9619, 9626, 9627, 9635, 9643, 9659, 9674, 9681, 9683, 9698, 9699, 9705, 9707, 9713, 9714, 9722, 9737, 9739, 9746, 9753, 9754, 9761, 9762, 9770, 9771, 9777, 9785, 9786, 9787, 9794, 9795]
def posList : List (Nat × Nat) := [(9601, 2), (9602, 2), (9605, 1), (9606, 1), (9607, 1), (9611, 2), (9613, 1), (9614, 1), (9615, 1), (9618, 2), (9622, 1), (9623, 1), (9629, 1), (9631, 1), (9634, 2), (9637, 1), (9638, 1), (9641, 2), (9642, 2), (9645, 1), (9646, 1), (9647, 1), (9649, 2), (9651, 2), (9654, 3), (9655, 1), (9658, 2), (9661, 1), (9662, 1), (9663, 1), (9665, 2), (9667, 2), (9669, 1), (9670, 1), (9671, 1), (9673, 4), (9677, 1), (9678, 1), (9679, 1), (9682, 2), (9685, 1), (9686, 1), (9687, 1), (9689, 2), (9690, 2), (9691, 2), (9694, 1), (9695, 1), (9697, 2), (9701, 3), (9703, 1), (9706, 2), (9709, 1), (9710, 1), (9715, 2), (9717, 1), (9718, 1), (9719, 1), (9721, 2), (9723, 2), (9726, 1), (9727, 1), (9730, 2), (9731, 2), (9733, 1), (9734, 1), (9735, 1), (9741, 1), (9742, 1), (9743, 1), (9745, 2), (9749, 1), (9755, 2), (9757, 1), (9758, 1), (9759, 1), (9763, 2), (9766, 1), (9767, 1), (9769, 2), (9773, 1), (9778, 2), (9779, 2), (9781, 1), (9782, 3), (9789, 1), (9790, 3), (9791, 1), (9793, 2), (9797, 3), (9798, 3), (9799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero49F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos49F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck49F

#print axioms MonskyCheck49F.sel_zero49F
#print axioms MonskyCheck49F.sel_pos49F
