/-
  bsd/MonskyCheck144F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 28601 ≤ n ≤ 28800, the lists of
  bsd/MonskyCheck144, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero144F   s₂(n) = 0 for every n in zeroList
    sel_pos144F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck144F
open MonskyCheck MonskyFast

def zeroList : List Nat := [28603, 28609, 28610, 28617, 28619, 28626, 28627, 28635, 28641, 28643, 28651, 28659, 28666, 28682, 28689, 28698, 28699, 28707, 28713, 28715, 28722, 28723, 28754, 28761, 28762, 28771, 28778, 28779, 28785, 28786, 28787, 28795]
def posList : List (Nat × Nat) := [(28601, 2), (28605, 1), (28606, 1), (28607, 1), (28613, 1), (28614, 3), (28615, 1), (28618, 2), (28621, 1), (28622, 1), (28623, 1), (28630, 1), (28631, 1), (28633, 2), (28634, 2), (28637, 1), (28639, 1), (28642, 2), (28645, 1), (28646, 1), (28649, 2), (28653, 1), (28654, 1), (28655, 3), (28657, 2), (28658, 2), (28661, 1), (28662, 1), (28663, 1), (28667, 2), (28669, 1), (28670, 1), (28671, 1), (28673, 2), (28678, 1), (28679, 1), (28681, 2), (28685, 1), (28686, 1), (28687, 1), (28690, 2), (28691, 2), (28693, 1), (28694, 1), (28695, 1), (28697, 2), (28702, 3), (28703, 1), (28705, 2), (28706, 2), (28709, 1), (28711, 1), (28718, 1), (28721, 2), (28726, 1), (28727, 1), (28729, 2), (28731, 2), (28733, 1), (28734, 1), (28735, 1), (28738, 2), (28739, 2), (28741, 3), (28742, 1), (28743, 1), (28745, 2), (28747, 2), (28751, 1), (28753, 2), (28757, 1), (28758, 1), (28759, 1), (28765, 1), (28766, 1), (28767, 1), (28769, 2), (28770, 2), (28774, 1), (28777, 2), (28781, 1), (28783, 1), (28789, 1), (28790, 1), (28793, 2), (28794, 2), (28797, 1), (28799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero144F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos144F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck144F

#print axioms MonskyCheck144F.sel_zero144F
#print axioms MonskyCheck144F.sel_pos144F
