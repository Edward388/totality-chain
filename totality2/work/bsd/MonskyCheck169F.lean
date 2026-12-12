/-
  bsd/MonskyCheck169F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 33601 ≤ n ≤ 33800, the lists of
  bsd/MonskyCheck169, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero169F   s₂(n) = 0 for every n in zeroList
    sel_pos169F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck169F
open MonskyCheck MonskyFast

def zeroList : List Nat := [33602, 33609, 33611, 33618, 33619, 33626, 33627, 33634, 33643, 33657, 33658, 33659, 33667, 33681, 33682, 33689, 33690, 33698, 33707, 33715, 33729, 33730, 33731, 33737, 33738, 33739, 33747, 33753, 33754, 33755, 33762, 33763, 33770, 33794]
def posList : List (Nat × Nat) := [(33601, 2), (33603, 2), (33605, 1), (33607, 1), (33610, 2), (33613, 1), (33617, 2), (33621, 1), (33622, 1), (33623, 1), (33629, 1), (33630, 1), (33637, 1), (33639, 1), (33641, 2), (33645, 1), (33646, 1), (33647, 1), (33649, 2), (33653, 3), (33654, 1), (33655, 1), (33661, 3), (33662, 1), (33665, 2), (33666, 2), (33670, 1), (33671, 1), (33673, 2), (33674, 2), (33677, 1), (33679, 1), (33683, 2), (33685, 1), (33686, 1), (33691, 2), (33693, 1), (33694, 1), (33695, 1), (33697, 2), (33699, 2), (33701, 1), (33702, 1), (33703, 1), (33706, 2), (33709, 1), (33710, 1), (33711, 1), (33713, 2), (33717, 1), (33718, 1), (33719, 3), (33721, 2), (33722, 2), (33726, 1), (33727, 1), (33733, 1), (33734, 1), (33735, 1), (33742, 1), (33743, 1), (33745, 2), (33746, 2), (33749, 1), (33751, 1), (33757, 1), (33758, 1), (33765, 1), (33766, 1), (33767, 1), (33769, 2), (33771, 2), (33773, 1), (33774, 3), (33778, 2), (33779, 2), (33781, 1), (33782, 1), (33783, 1), (33785, 2), (33787, 2), (33789, 1), (33790, 1), (33791, 1), (33793, 2), (33797, 1), (33798, 1), (33799, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero169F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos169F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck169F

#print axioms MonskyCheck169F.sel_zero169F
#print axioms MonskyCheck169F.sel_pos169F
