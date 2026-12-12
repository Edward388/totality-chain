/-
  bsd/MonskyCheck184F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 36601 ≤ n ≤ 36800, the lists of
  bsd/MonskyCheck184, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero184F   s₂(n) = 0 for every n in zeroList
    sel_pos184F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck184F
open MonskyCheck MonskyFast

def zeroList : List Nat := [36602, 36609, 36611, 36619, 36627, 36633, 36634, 36635, 36641, 36643, 36649, 36651, 36667, 36674, 36681, 36682, 36683, 36689, 36690, 36691, 36698, 36699, 36705, 36714, 36715, 36722, 36730, 36731, 36739, 36746, 36753, 36762, 36769, 36770, 36771, 36779, 36785, 36786, 36787, 36794, 36795]
def posList : List (Nat × Nat) := [(36601, 2), (36605, 3), (36606, 1), (36607, 1), (36610, 2), (36613, 1), (36614, 1), (36615, 1), (36617, 2), (36618, 2), (36622, 1), (36623, 1), (36626, 2), (36629, 1), (36631, 3), (36637, 1), (36638, 1), (36642, 2), (36645, 1), (36646, 3), (36647, 1), (36653, 1), (36654, 1), (36655, 1), (36658, 2), (36659, 2), (36661, 3), (36662, 1), (36665, 2), (36669, 1), (36670, 1), (36671, 1), (36677, 1), (36678, 1), (36679, 1), (36685, 1), (36686, 3), (36687, 1), (36694, 1), (36695, 1), (36697, 2), (36706, 2), (36707, 2), (36709, 1), (36710, 1), (36713, 2), (36717, 1), (36718, 1), (36719, 3), (36721, 2), (36723, 2), (36726, 3), (36727, 1), (36733, 1), (36734, 1), (36735, 3), (36737, 4), (36741, 1), (36742, 1), (36743, 1), (36745, 2), (36749, 1), (36751, 3), (36754, 2), (36755, 2), (36757, 1), (36758, 1), (36759, 1), (36761, 2), (36763, 2), (36766, 3), (36767, 1), (36773, 1), (36777, 2), (36778, 2), (36781, 1), (36782, 1), (36789, 1), (36790, 1), (36791, 1), (36793, 2), (36797, 1), (36798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero184F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos184F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck184F

#print axioms MonskyCheck184F.sel_zero184F
#print axioms MonskyCheck184F.sel_pos184F
