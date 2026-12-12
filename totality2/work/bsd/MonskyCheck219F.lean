/-
  bsd/MonskyCheck219F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 43601 ≤ n ≤ 43800, the lists of
  bsd/MonskyCheck219, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero219F   s₂(n) = 0 for every n in zeroList
    sel_pos219F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck219F
open MonskyCheck MonskyFast

def zeroList : List Nat := [43601, 43603, 43611, 43626, 43627, 43635, 43642, 43651, 43667, 43674, 43683, 43689, 43690, 43691, 43698, 43699, 43707, 43714, 43715, 43723, 43730, 43738, 43739, 43747, 43754, 43755, 43761, 43763, 43770, 43778, 43786, 43787]
def posList : List (Nat × Nat) := [(43606, 1), (43607, 1), (43609, 2), (43613, 1), (43615, 1), (43617, 2), (43618, 2), (43619, 2), (43621, 3), (43622, 3), (43629, 1), (43630, 1), (43631, 1), (43633, 2), (43634, 2), (43637, 1), (43638, 1), (43643, 2), (43645, 1), (43646, 1), (43647, 1), (43649, 2), (43653, 1), (43654, 1), (43655, 1), (43657, 2), (43658, 2), (43661, 1), (43662, 1), (43663, 3), (43665, 2), (43666, 2), (43669, 1), (43670, 1), (43671, 1), (43673, 2), (43678, 1), (43679, 3), (43682, 2), (43685, 1), (43693, 1), (43694, 1), (43697, 2), (43701, 1), (43702, 1), (43703, 1), (43705, 2), (43709, 3), (43710, 1), (43711, 1), (43717, 1), (43718, 1), (43719, 1), (43721, 2), (43726, 1), (43727, 1), (43729, 2), (43733, 1), (43734, 1), (43735, 1), (43737, 2), (43741, 1), (43742, 1), (43743, 1), (43745, 2), (43746, 2), (43751, 1), (43753, 2), (43759, 1), (43762, 2), (43765, 1), (43766, 1), (43769, 2), (43773, 1), (43774, 1), (43777, 2), (43779, 2), (43781, 1), (43782, 3), (43783, 1), (43789, 1), (43790, 1), (43791, 1), (43793, 2), (43795, 2), (43797, 1), (43798, 1), (43799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero219F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos219F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck219F

#print axioms MonskyCheck219F.sel_zero219F
#print axioms MonskyCheck219F.sel_pos219F
