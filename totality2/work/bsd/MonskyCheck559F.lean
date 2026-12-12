/-
  bsd/MonskyCheck559F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 111601 ≤ n ≤ 111800, the lists of
  bsd/MonskyCheck559, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero559F   s₂(n) = 0 for every n in zeroList
    sel_pos559F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck559F
open MonskyCheck MonskyFast

def zeroList : List Nat := [111611, 111626, 111633, 111635, 111651, 111657, 111658, 111659, 111665, 111666, 111667, 111674, 111682, 111689, 111706, 111714, 111715, 111722, 111729, 111730, 111731, 111738, 111739, 111746, 111770, 111777, 111779, 111786, 111787, 111793, 111795]
def posList : List (Nat × Nat) := [(111601, 2), (111602, 4), (111603, 2), (111605, 3), (111606, 1), (111607, 3), (111610, 2), (111613, 1), (111614, 1), (111615, 1), (111617, 2), (111621, 1), (111623, 1), (111629, 1), (111631, 1), (111634, 2), (111637, 1), (111638, 1), (111639, 1), (111641, 2), (111642, 2), (111643, 2), (111646, 1), (111647, 1), (111649, 2), (111653, 1), (111655, 1), (111661, 1), (111662, 1), (111669, 1), (111670, 1), (111673, 2), (111677, 1), (111678, 1), (111679, 1), (111685, 1), (111686, 1), (111687, 1), (111691, 2), (111693, 1), (111694, 1), (111695, 3), (111697, 2), (111698, 2), (111701, 1), (111702, 1), (111703, 1), (111705, 2), (111707, 2), (111710, 1), (111711, 1), (111713, 2), (111718, 3), (111719, 3), (111721, 2), (111723, 2), (111727, 1), (111733, 1), (111734, 3), (111737, 2), (111741, 1), (111742, 1), (111743, 1), (111745, 2), (111749, 1), (111751, 1), (111754, 2), (111755, 2), (111757, 1), (111758, 1), (111759, 1), (111761, 2), (111763, 2), (111765, 1), (111766, 1), (111767, 1), (111773, 1), (111774, 1), (111778, 2), (111781, 1), (111782, 1), (111783, 1), (111785, 2), (111790, 1), (111791, 1), (111794, 2), (111797, 1), (111799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero559F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos559F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck559F

#print axioms MonskyCheck559F.sel_zero559F
#print axioms MonskyCheck559F.sel_pos559F
