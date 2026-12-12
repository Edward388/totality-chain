/-
  bsd/MonskyCheck1009F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 201601 ≤ n ≤ 201800, the lists of
  bsd/MonskyCheck1009, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1009F   s₂(n) = 0 for every n in zeroList
    sel_pos1009F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1009F
open MonskyCheck MonskyFast

def zeroList : List Nat := [201611, 201633, 201634, 201641, 201642, 201643, 201651, 201657, 201658, 201666, 201667, 201674, 201682, 201683, 201689, 201705, 201706, 201713, 201714, 201715, 201730, 201731, 201737, 201746, 201747, 201754, 201770, 201777, 201779, 201787, 201794]
def posList : List (Nat × Nat) := [(201602, 2), (201603, 2), (201605, 3), (201606, 3), (201607, 1), (201610, 2), (201613, 3), (201614, 3), (201615, 3), (201619, 2), (201621, 3), (201622, 1), (201623, 1), (201626, 2), (201629, 1), (201630, 1), (201631, 1), (201637, 1), (201638, 3), (201639, 1), (201646, 1), (201647, 1), (201649, 2), (201653, 1), (201655, 1), (201659, 2), (201661, 1), (201662, 1), (201665, 2), (201669, 1), (201670, 1), (201671, 1), (201673, 2), (201677, 3), (201678, 1), (201679, 3), (201685, 1), (201686, 1), (201687, 1), (201691, 2), (201693, 1), (201694, 1), (201695, 1), (201697, 2), (201698, 2), (201701, 1), (201702, 1), (201703, 3), (201709, 1), (201710, 1), (201711, 1), (201718, 1), (201719, 1), (201721, 2), (201723, 2), (201727, 1), (201729, 2), (201734, 1), (201738, 2), (201739, 2), (201741, 1), (201742, 1), (201743, 1), (201745, 2), (201749, 1), (201751, 1), (201755, 2), (201757, 1), (201758, 3), (201759, 1), (201761, 2), (201763, 2), (201765, 1), (201766, 1), (201767, 1), (201769, 2), (201773, 1), (201774, 1), (201778, 4), (201781, 1), (201783, 1), (201785, 2), (201790, 1), (201791, 1), (201793, 2), (201795, 2), (201797, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1009F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1009F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1009F

#print axioms MonskyCheck1009F.sel_zero1009F
#print axioms MonskyCheck1009F.sel_pos1009F
