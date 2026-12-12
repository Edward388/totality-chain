/-
  bsd/MonskyCheck29F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 5601 ≤ n ≤ 5800, the lists of
  bsd/MonskyCheck29, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero29F   s₂(n) = 0 for every n in zeroList
    sel_pos29F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck29F
open MonskyCheck MonskyFast

def zeroList : List Nat := [5601, 5603, 5611, 5626, 5633, 5649, 5651, 5659, 5665, 5667, 5673, 5674, 5682, 5683, 5705, 5721, 5722, 5723, 5739, 5745, 5753, 5754, 5762, 5763, 5770, 5779, 5793]
def posList : List (Nat × Nat) := [(5602, 2), (5605, 1), (5606, 1), (5609, 2), (5610, 2), (5613, 1), (5614, 3), (5615, 1), (5617, 2), (5619, 2), (5621, 1), (5622, 3), (5623, 1), (5627, 2), (5629, 3), (5630, 1), (5631, 1), (5637, 1), (5638, 1), (5639, 1), (5641, 2), (5642, 2), (5645, 3), (5646, 1), (5647, 1), (5653, 1), (5654, 3), (5655, 1), (5657, 2), (5658, 2), (5662, 1), (5663, 3), (5666, 2), (5669, 1), (5671, 1), (5677, 1), (5678, 1), (5681, 2), (5685, 1), (5686, 1), (5689, 2), (5690, 2), (5691, 2), (5693, 1), (5694, 1), (5695, 1), (5698, 2), (5699, 2), (5701, 1), (5702, 1), (5703, 1), (5707, 2), (5709, 1), (5710, 1), (5711, 1), (5713, 2), (5714, 2), (5717, 1), (5718, 1), (5719, 1), (5726, 1), (5727, 1), (5729, 2), (5730, 2), (5731, 2), (5734, 1), (5735, 1), (5737, 2), (5738, 2), (5741, 1), (5743, 1), (5747, 2), (5749, 1), (5755, 2), (5757, 1), (5758, 1), (5759, 1), (5761, 2), (5765, 1), (5767, 3), (5771, 2), (5773, 1), (5774, 1), (5777, 2), (5781, 1), (5783, 1), (5785, 2), (5786, 2), (5789, 1), (5790, 1), (5791, 1), (5794, 2), (5795, 2), (5797, 1), (5798, 1), (5799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero29F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos29F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck29F

#print axioms MonskyCheck29F.sel_zero29F
#print axioms MonskyCheck29F.sel_pos29F
