/-
  bsd/MonskyCheck464F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 92601 ≤ n ≤ 92800, the lists of
  bsd/MonskyCheck464, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero464F   s₂(n) = 0 for every n in zeroList
    sel_pos464F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck464F
open MonskyCheck MonskyFast

def zeroList : List Nat := [92602, 92603, 92609, 92611, 92617, 92618, 92626, 92627, 92634, 92642, 92643, 92649, 92658, 92667, 92683, 92689, 92698, 92699, 92706, 92707, 92715, 92723, 92729, 92730, 92731, 92739, 92746, 92747, 92755, 92762, 92770, 92779, 92793, 92795]
def posList : List (Nat × Nat) := [(92605, 3), (92606, 1), (92607, 1), (92613, 1), (92614, 1), (92615, 1), (92621, 1), (92622, 1), (92623, 1), (92629, 1), (92630, 1), (92631, 1), (92633, 4), (92635, 2), (92638, 1), (92639, 1), (92641, 2), (92645, 1), (92647, 1), (92651, 2), (92653, 1), (92654, 1), (92657, 2), (92661, 1), (92662, 1), (92663, 1), (92665, 2), (92666, 2), (92669, 1), (92670, 1), (92671, 1), (92674, 2), (92677, 1), (92678, 1), (92679, 1), (92681, 2), (92685, 1), (92687, 3), (92690, 2), (92693, 1), (92694, 1), (92695, 1), (92701, 1), (92702, 1), (92703, 1), (92705, 2), (92710, 1), (92711, 1), (92713, 2), (92714, 2), (92717, 1), (92719, 1), (92721, 2), (92722, 2), (92726, 1), (92733, 1), (92734, 1), (92735, 1), (92737, 2), (92738, 2), (92741, 1), (92742, 1), (92743, 1), (92749, 3), (92751, 1), (92753, 2), (92758, 3), (92759, 1), (92761, 2), (92765, 1), (92766, 1), (92767, 1), (92771, 4), (92773, 3), (92774, 3), (92782, 3), (92783, 3), (92785, 2), (92786, 4), (92787, 2), (92789, 1), (92791, 1), (92794, 2), (92797, 1), (92798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero464F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos464F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck464F

#print axioms MonskyCheck464F.sel_zero464F
#print axioms MonskyCheck464F.sel_pos464F
