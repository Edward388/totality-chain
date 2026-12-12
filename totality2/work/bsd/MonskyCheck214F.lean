/-
  bsd/MonskyCheck214F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 42601 ≤ n ≤ 42800, the lists of
  bsd/MonskyCheck214, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero214F   s₂(n) = 0 for every n in zeroList
    sel_pos214F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck214F
open MonskyCheck MonskyFast

def zeroList : List Nat := [42603, 42609, 42610, 42611, 42617, 42619, 42634, 42635, 42643, 42659, 42665, 42666, 42667, 42673, 42674, 42682, 42683, 42698, 42699, 42706, 42715, 42729, 42730, 42731, 42745, 42746, 42747, 42753, 42755, 42763, 42769, 42771, 42779, 42787, 42794]
def posList : List (Nat × Nat) := [(42601, 2), (42602, 2), (42605, 3), (42607, 3), (42613, 1), (42614, 1), (42618, 2), (42621, 1), (42622, 1), (42623, 1), (42626, 2), (42627, 2), (42629, 1), (42631, 3), (42637, 1), (42638, 1), (42639, 1), (42641, 2), (42645, 1), (42646, 1), (42647, 1), (42649, 2), (42653, 1), (42654, 1), (42655, 1), (42657, 2), (42658, 2), (42661, 1), (42662, 1), (42663, 1), (42670, 1), (42671, 1), (42677, 1), (42681, 2), (42685, 1), (42686, 3), (42689, 2), (42690, 2), (42691, 2), (42693, 1), (42694, 1), (42695, 1), (42697, 2), (42701, 1), (42702, 1), (42703, 1), (42707, 2), (42709, 1), (42710, 1), (42711, 1), (42717, 1), (42718, 1), (42719, 1), (42721, 2), (42722, 2), (42726, 1), (42727, 1), (42733, 1), (42734, 3), (42735, 1), (42737, 2), (42738, 2), (42739, 2), (42742, 3), (42743, 1), (42749, 1), (42751, 1), (42754, 2), (42758, 1), (42761, 2), (42762, 2), (42765, 1), (42766, 1), (42767, 1), (42770, 2), (42773, 1), (42774, 3), (42778, 2), (42781, 1), (42782, 1), (42783, 1), (42785, 2), (42789, 1), (42790, 1), (42791, 3), (42793, 2), (42797, 1), (42798, 1), (42799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero214F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos214F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck214F

#print axioms MonskyCheck214F.sel_zero214F
#print axioms MonskyCheck214F.sel_pos214F
