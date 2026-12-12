/-
  bsd/MonskyCheck94F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 18601 ≤ n ≤ 18800, the lists of
  bsd/MonskyCheck94, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero94F   s₂(n) = 0 for every n in zeroList
    sel_pos94F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck94F
open MonskyCheck MonskyFast

def zeroList : List Nat := [18601, 18609, 18610, 18611, 18619, 18626, 18633, 18635, 18642, 18643, 18658, 18681, 18682, 18683, 18689, 18690, 18691, 18698, 18730, 18731, 18739, 18745, 18770, 18771, 18778, 18779, 18786, 18787, 18794]
def posList : List (Nat × Nat) := [(18602, 2), (18606, 1), (18607, 3), (18613, 1), (18614, 1), (18615, 1), (18617, 2), (18618, 2), (18622, 1), (18623, 1), (18627, 2), (18629, 3), (18631, 1), (18637, 1), (18638, 1), (18641, 2), (18645, 1), (18646, 1), (18647, 1), (18649, 4), (18651, 2), (18653, 1), (18654, 1), (18655, 1), (18659, 2), (18661, 1), (18662, 1), (18663, 1), (18665, 2), (18667, 2), (18670, 1), (18671, 1), (18673, 2), (18674, 2), (18677, 1), (18678, 3), (18679, 1), (18685, 3), (18686, 1), (18687, 1), (18694, 1), (18695, 1), (18697, 2), (18699, 2), (18701, 1), (18703, 1), (18705, 2), (18706, 2), (18707, 2), (18709, 1), (18710, 1), (18713, 2), (18714, 2), (18715, 2), (18717, 1), (18719, 1), (18721, 4), (18722, 2), (18726, 3), (18727, 1), (18733, 1), (18734, 1), (18735, 3), (18737, 2), (18741, 1), (18742, 1), (18743, 1), (18746, 2), (18749, 1), (18751, 3), (18753, 2), (18754, 2), (18757, 1), (18758, 3), (18761, 4), (18762, 2), (18763, 2), (18766, 1), (18773, 1), (18777, 2), (18781, 1), (18782, 1), (18789, 1), (18790, 1), (18791, 1), (18793, 2), (18795, 2), (18797, 1), (18798, 1), (18799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero94F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos94F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck94F

#print axioms MonskyCheck94F.sel_zero94F
#print axioms MonskyCheck94F.sel_pos94F
