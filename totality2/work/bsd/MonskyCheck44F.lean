/-
  bsd/MonskyCheck44F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 8601 ≤ n ≤ 8800, the lists of
  bsd/MonskyCheck44, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero44F   s₂(n) = 0 for every n in zeroList
    sel_pos44F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck44F
open MonskyCheck MonskyFast

def zeroList : List Nat := [8602, 8610, 8611, 8618, 8626, 8627, 8642, 8643, 8651, 8657, 8659, 8666, 8682, 8691, 8697, 8698, 8699, 8706, 8707, 8714, 8715, 8723, 8731, 8745, 8746, 8747, 8754, 8755, 8769, 8770, 8777, 8778, 8779, 8785, 8787, 8794]
def posList : List (Nat × Nat) := [(8601, 2), (8603, 2), (8605, 3), (8606, 1), (8607, 1), (8609, 2), (8614, 1), (8615, 1), (8617, 2), (8621, 3), (8623, 1), (8629, 1), (8630, 1), (8633, 4), (8634, 2), (8635, 2), (8637, 1), (8638, 3), (8639, 1), (8641, 2), (8645, 1), (8646, 1), (8647, 1), (8653, 3), (8654, 1), (8655, 1), (8661, 1), (8662, 1), (8663, 1), (8665, 2), (8669, 1), (8671, 3), (8674, 2), (8677, 1), (8678, 1), (8679, 1), (8681, 2), (8683, 2), (8686, 1), (8687, 1), (8689, 2), (8690, 2), (8693, 1), (8695, 1), (8701, 3), (8702, 1), (8705, 2), (8709, 1), (8710, 1), (8711, 3), (8713, 2), (8717, 1), (8718, 1), (8719, 1), (8726, 1), (8727, 1), (8729, 2), (8733, 1), (8734, 1), (8735, 1), (8737, 2), (8738, 4), (8741, 1), (8742, 1), (8743, 1), (8749, 3), (8751, 1), (8753, 2), (8758, 1), (8759, 1), (8761, 2), (8762, 2), (8763, 2), (8765, 1), (8767, 1), (8773, 1), (8774, 3), (8781, 1), (8782, 1), (8783, 1), (8786, 2), (8789, 1), (8790, 1), (8791, 1), (8795, 2), (8797, 1), (8798, 1), (8799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero44F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos44F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck44F

#print axioms MonskyCheck44F.sel_zero44F
#print axioms MonskyCheck44F.sel_pos44F
