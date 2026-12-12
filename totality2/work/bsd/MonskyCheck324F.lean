/-
  bsd/MonskyCheck324F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 64601 ≤ n ≤ 64800, the lists of
  bsd/MonskyCheck324, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero324F   s₂(n) = 0 for every n in zeroList
    sel_pos324F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck324F
open MonskyCheck MonskyFast

def zeroList : List Nat := [64603, 64618, 64626, 64627, 64634, 64641, 64651, 64657, 64658, 64667, 64682, 64689, 64690, 64691, 64698, 64699, 64707, 64714, 64730, 64745, 64747, 64761, 64762, 64763, 64771, 64777, 64786, 64787]
def posList : List (Nat × Nat) := [(64601, 2), (64605, 1), (64606, 1), (64609, 2), (64610, 2), (64613, 1), (64615, 1), (64617, 2), (64621, 1), (64622, 1), (64623, 1), (64630, 1), (64633, 2), (64635, 2), (64637, 3), (64639, 1), (64642, 2), (64643, 2), (64645, 1), (64646, 1), (64649, 2), (64653, 1), (64654, 1), (64655, 1), (64659, 2), (64661, 1), (64662, 1), (64663, 1), (64666, 2), (64669, 1), (64670, 1), (64671, 1), (64673, 2), (64677, 1), (64678, 1), (64679, 1), (64681, 2), (64685, 3), (64686, 1), (64687, 3), (64693, 1), (64694, 1), (64695, 1), (64697, 2), (64702, 1), (64703, 1), (64705, 2), (64706, 2), (64709, 1), (64711, 1), (64713, 2), (64717, 1), (64718, 1), (64721, 2), (64722, 2), (64723, 2), (64726, 1), (64731, 2), (64733, 1), (64734, 1), (64738, 2), (64739, 2), (64741, 1), (64742, 1), (64743, 1), (64749, 1), (64751, 1), (64753, 4), (64754, 2), (64758, 3), (64759, 1), (64765, 1), (64766, 1), (64767, 1), (64769, 2), (64770, 2), (64774, 1), (64779, 2), (64781, 1), (64783, 1), (64785, 2), (64789, 1), (64790, 1), (64793, 2), (64794, 2), (64795, 2), (64797, 1), (64798, 1), (64799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero324F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos324F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck324F

#print axioms MonskyCheck324F.sel_zero324F
#print axioms MonskyCheck324F.sel_pos324F
