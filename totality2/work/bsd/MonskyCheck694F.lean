/-
  bsd/MonskyCheck694F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 138601 ≤ n ≤ 138800, the lists of
  bsd/MonskyCheck694, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero694F   s₂(n) = 0 for every n in zeroList
    sel_pos694F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck694F
open MonskyCheck MonskyFast

def zeroList : List Nat := [138602, 138611, 138633, 138634, 138642, 138651, 138657, 138658, 138659, 138682, 138683, 138689, 138691, 138697, 138705, 138707, 138713, 138714, 138715, 138721, 138722, 138723, 138729, 138730, 138731, 138738, 138739, 138754, 138761, 138763, 138770, 138777, 138778, 138786, 138794, 138795]
def posList : List (Nat × Nat) := [(138601, 2), (138603, 2), (138605, 1), (138606, 3), (138607, 1), (138610, 2), (138613, 1), (138614, 1), (138615, 3), (138617, 2), (138619, 2), (138622, 1), (138623, 1), (138626, 2), (138629, 1), (138630, 1), (138631, 1), (138635, 2), (138637, 1), (138638, 3), (138639, 3), (138641, 2), (138643, 2), (138646, 1), (138647, 1), (138649, 2), (138653, 3), (138655, 1), (138661, 1), (138662, 1), (138665, 2), (138667, 2), (138669, 1), (138671, 1), (138673, 2), (138674, 2), (138677, 1), (138678, 1), (138679, 1), (138685, 1), (138686, 3), (138687, 1), (138693, 1), (138694, 1), (138695, 1), (138698, 2), (138701, 1), (138702, 1), (138703, 1), (138706, 2), (138709, 1), (138710, 1), (138711, 1), (138718, 1), (138727, 1), (138733, 1), (138734, 3), (138737, 4), (138741, 1), (138742, 1), (138743, 1), (138745, 2), (138746, 2), (138747, 2), (138751, 1), (138755, 2), (138757, 1), (138758, 1), (138759, 1), (138766, 1), (138767, 1), (138769, 2), (138773, 3), (138774, 1), (138779, 2), (138781, 1), (138782, 3), (138783, 1), (138785, 4), (138790, 1), (138791, 1), (138793, 2), (138797, 1), (138799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero694F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos694F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck694F

#print axioms MonskyCheck694F.sel_zero694F
#print axioms MonskyCheck694F.sel_pos694F
