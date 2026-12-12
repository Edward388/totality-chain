/-
  bsd/MonskyCheck234F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 46601 ≤ n ≤ 46800, the lists of
  bsd/MonskyCheck234, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero234F   s₂(n) = 0 for every n in zeroList
    sel_pos234F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck234F
open MonskyCheck MonskyFast

def zeroList : List Nat := [46603, 46610, 46617, 46618, 46619, 46626, 46634, 46643, 46651, 46666, 46667, 46673, 46689, 46691, 46698, 46699, 46707, 46713, 46714, 46715, 46721, 46723, 46729, 46730, 46747, 46761, 46762, 46763, 46771, 46779, 46786, 46787, 46794]
def posList : List (Nat × Nat) := [(46601, 2), (46605, 1), (46606, 3), (46607, 1), (46609, 2), (46613, 1), (46614, 3), (46615, 1), (46621, 1), (46622, 1), (46623, 1), (46627, 2), (46630, 1), (46631, 1), (46633, 2), (46635, 2), (46637, 1), (46639, 1), (46641, 2), (46642, 2), (46645, 1), (46646, 1), (46649, 2), (46653, 1), (46654, 1), (46655, 1), (46657, 2), (46658, 4), (46659, 2), (46661, 1), (46662, 1), (46663, 1), (46669, 1), (46670, 1), (46671, 1), (46677, 1), (46678, 1), (46679, 1), (46681, 2), (46682, 2), (46685, 1), (46686, 1), (46687, 1), (46690, 2), (46693, 1), (46694, 1), (46695, 1), (46702, 1), (46703, 1), (46705, 2), (46709, 1), (46711, 3), (46717, 1), (46718, 3), (46722, 2), (46726, 1), (46727, 1), (46731, 2), (46733, 1), (46734, 1), (46735, 3), (46738, 2), (46739, 2), (46741, 1), (46742, 1), (46743, 1), (46745, 2), (46749, 1), (46751, 1), (46753, 2), (46754, 4), (46757, 1), (46758, 1), (46759, 1), (46765, 1), (46766, 1), (46767, 1), (46769, 2), (46770, 2), (46774, 1), (46777, 2), (46778, 2), (46781, 1), (46783, 1), (46785, 2), (46789, 1), (46790, 1), (46793, 4), (46797, 1), (46798, 1), (46799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero234F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos234F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck234F

#print axioms MonskyCheck234F.sel_zero234F
#print axioms MonskyCheck234F.sel_pos234F
