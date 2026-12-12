/-
  bsd/MonskyCheck499F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 99601 ≤ n ≤ 99800, the lists of
  bsd/MonskyCheck499, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero499F   s₂(n) = 0 for every n in zeroList
    sel_pos499F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck499F
open MonskyCheck MonskyFast

def zeroList : List Nat := [99609, 99611, 99618, 99627, 99633, 99635, 99643, 99649, 99651, 99658, 99667, 99681, 99682, 99683, 99690, 99691, 99706, 99707, 99714, 99722, 99730, 99731, 99737, 99746, 99753, 99754, 99779, 99785, 99787, 99795]
def posList : List (Nat × Nat) := [(99601, 2), (99602, 2), (99605, 1), (99606, 1), (99607, 1), (99610, 2), (99613, 1), (99614, 1), (99615, 1), (99619, 2), (99622, 1), (99623, 1), (99626, 2), (99629, 1), (99631, 1), (99634, 2), (99637, 3), (99638, 1), (99641, 2), (99642, 2), (99645, 3), (99646, 1), (99647, 1), (99653, 1), (99654, 1), (99655, 3), (99659, 2), (99661, 1), (99662, 1), (99663, 1), (99665, 2), (99669, 1), (99670, 1), (99671, 1), (99673, 2), (99674, 2), (99677, 1), (99678, 1), (99679, 1), (99685, 1), (99686, 1), (99687, 1), (99689, 2), (99694, 3), (99695, 1), (99697, 2), (99698, 2), (99699, 2), (99701, 1), (99703, 1), (99709, 1), (99713, 2), (99717, 1), (99718, 1), (99719, 1), (99721, 2), (99723, 2), (99726, 1), (99727, 1), (99733, 1), (99734, 1), (99735, 3), (99739, 2), (99741, 1), (99742, 1), (99743, 3), (99745, 2), (99749, 3), (99751, 3), (99755, 2), (99757, 1), (99758, 3), (99759, 1), (99761, 2), (99762, 2), (99763, 2), (99766, 1), (99767, 1), (99769, 2), (99770, 2), (99771, 2), (99773, 3), (99777, 2), (99778, 2), (99781, 1), (99782, 1), (99786, 2), (99789, 1), (99790, 1), (99791, 1), (99793, 2), (99794, 2), (99797, 1), (99798, 3), (99799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero499F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos499F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck499F

#print axioms MonskyCheck499F.sel_zero499F
#print axioms MonskyCheck499F.sel_pos499F
