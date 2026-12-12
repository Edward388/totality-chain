/-
  bsd/MonskyCheck444F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 88601 ≤ n ≤ 88800, the lists of
  bsd/MonskyCheck444, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero444F   s₂(n) = 0 for every n in zeroList
    sel_pos444F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck444F
open MonskyCheck MonskyFast

def zeroList : List Nat := [88602, 88603, 88610, 88611, 88617, 88626, 88635, 88643, 88649, 88651, 88667, 88673, 88674, 88683, 88699, 88714, 88715, 88738, 88746, 88747, 88761, 88762, 88763, 88771, 88778, 88779, 88787]
def posList : List (Nat × Nat) := [(88601, 2), (88606, 3), (88607, 1), (88609, 2), (88613, 1), (88615, 1), (88618, 2), (88619, 2), (88621, 1), (88622, 3), (88627, 2), (88629, 1), (88630, 1), (88631, 3), (88633, 2), (88634, 2), (88637, 1), (88638, 1), (88639, 3), (88642, 2), (88645, 3), (88646, 1), (88647, 1), (88653, 1), (88654, 1), (88655, 1), (88657, 2), (88658, 2), (88661, 1), (88662, 1), (88663, 1), (88665, 2), (88666, 2), (88669, 1), (88670, 1), (88671, 1), (88678, 1), (88679, 1), (88681, 2), (88682, 2), (88685, 1), (88687, 1), (88689, 2), (88691, 2), (88694, 1), (88697, 2), (88698, 2), (88701, 1), (88702, 1), (88703, 1), (88705, 2), (88706, 4), (88707, 2), (88709, 1), (88710, 1), (88711, 3), (88717, 1), (88718, 3), (88719, 1), (88721, 2), (88726, 1), (88727, 1), (88729, 2), (88730, 2), (88733, 3), (88734, 1), (88735, 1), (88737, 2), (88741, 1), (88742, 1), (88743, 1), (88745, 2), (88751, 1), (88753, 2), (88754, 2), (88755, 2), (88757, 1), (88759, 1), (88765, 3), (88766, 1), (88769, 2), (88770, 2), (88773, 1), (88774, 1), (88777, 2), (88781, 1), (88782, 1), (88783, 3), (88786, 2), (88789, 1), (88790, 1), (88791, 1), (88793, 2), (88795, 2), (88797, 1), (88798, 1), (88799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero444F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos444F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck444F

#print axioms MonskyCheck444F.sel_zero444F
#print axioms MonskyCheck444F.sel_pos444F
