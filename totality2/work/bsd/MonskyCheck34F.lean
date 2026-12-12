/-
  bsd/MonskyCheck34F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 6601 ≤ n ≤ 6800, the lists of
  bsd/MonskyCheck34, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero34F   s₂(n) = 0 for every n in zeroList
    sel_pos34F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck34F
open MonskyCheck MonskyFast

def zeroList : List Nat := [6602, 6603, 6609, 6610, 6611, 6619, 6635, 6643, 6659, 6666, 6667, 6691, 6698, 6699, 6715, 6721, 6729, 6730, 6731, 6738, 6739, 6746, 6753, 6754, 6755, 6763, 6770, 6778, 6779, 6785, 6794]
def posList : List (Nat × Nat) := [(6601, 2), (6605, 3), (6607, 1), (6613, 3), (6614, 1), (6617, 2), (6618, 2), (6621, 1), (6622, 1), (6623, 1), (6626, 2), (6629, 1), (6630, 1), (6631, 1), (6634, 2), (6637, 1), (6638, 1), (6639, 1), (6641, 2), (6645, 1), (6646, 1), (6649, 2), (6653, 1), (6654, 1), (6657, 2), (6658, 2), (6661, 1), (6662, 1), (6663, 1), (6665, 2), (6670, 1), (6671, 3), (6673, 2), (6674, 2), (6677, 1), (6679, 1), (6681, 2), (6682, 2), (6683, 2), (6685, 1), (6686, 1), (6689, 2), (6690, 2), (6693, 1), (6694, 1), (6695, 1), (6697, 2), (6701, 1), (6702, 1), (6703, 1), (6706, 2), (6707, 2), (6709, 1), (6710, 1), (6711, 1), (6717, 1), (6718, 1), (6719, 1), (6722, 2), (6726, 1), (6733, 1), (6734, 1), (6735, 1), (6737, 2), (6742, 1), (6743, 1), (6745, 2), (6747, 2), (6749, 1), (6751, 1), (6757, 3), (6758, 1), (6761, 2), (6765, 1), (6766, 1), (6767, 1), (6769, 2), (6771, 2), (6773, 3), (6774, 3), (6781, 1), (6782, 1), (6783, 1), (6787, 2), (6789, 1), (6790, 1), (6791, 1), (6793, 2), (6797, 1), (6798, 1), (6799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero34F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos34F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck34F

#print axioms MonskyCheck34F.sel_zero34F
#print axioms MonskyCheck34F.sel_pos34F
