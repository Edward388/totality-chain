/-
  bsd/MonskyCheck364F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 72601 ≤ n ≤ 72800, the lists of
  bsd/MonskyCheck364, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero364F   s₂(n) = 0 for every n in zeroList
    sel_pos364F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck364F
open MonskyCheck MonskyFast

def zeroList : List Nat := [72602, 72609, 72619, 72633, 72634, 72635, 72642, 72643, 72659, 72681, 72682, 72690, 72691, 72697, 72698, 72699, 72707, 72715, 72722, 72739, 72746, 72753, 72754, 72762, 72763, 72770, 72771, 72777, 72778, 72786, 72787, 72795]
def posList : List (Nat × Nat) := [(72601, 2), (72605, 1), (72606, 1), (72607, 3), (72610, 2), (72611, 2), (72613, 1), (72614, 1), (72615, 1), (72617, 2), (72622, 1), (72623, 1), (72626, 2), (72627, 2), (72629, 1), (72631, 1), (72637, 1), (72638, 1), (72641, 2), (72645, 1), (72646, 1), (72647, 1), (72649, 2), (72651, 2), (72653, 1), (72654, 1), (72655, 3), (72658, 2), (72661, 1), (72662, 1), (72663, 1), (72665, 2), (72669, 1), (72671, 1), (72673, 2), (72674, 2), (72677, 1), (72678, 1), (72679, 1), (72683, 2), (72685, 1), (72686, 1), (72687, 1), (72689, 2), (72694, 1), (72695, 1), (72701, 1), (72703, 1), (72705, 2), (72706, 2), (72709, 1), (72710, 1), (72713, 2), (72714, 2), (72717, 1), (72718, 1), (72719, 1), (72723, 2), (72726, 1), (72727, 1), (72730, 2), (72731, 2), (72733, 1), (72734, 1), (72735, 1), (72737, 2), (72741, 1), (72742, 1), (72743, 1), (72745, 2), (72749, 1), (72751, 1), (72755, 2), (72757, 1), (72758, 1), (72759, 1), (72761, 2), (72766, 1), (72767, 1), (72769, 2), (72773, 3), (72779, 2), (72781, 3), (72782, 3), (72785, 2), (72789, 1), (72790, 1), (72791, 1), (72793, 2), (72794, 2), (72797, 1), (72798, 1), (72799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero364F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos364F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck364F

#print axioms MonskyCheck364F.sel_zero364F
#print axioms MonskyCheck364F.sel_pos364F
