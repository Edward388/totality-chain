/-
  bsd/MonskyCheck574F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 114601 ≤ n ≤ 114800, the lists of
  bsd/MonskyCheck574, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero574F   s₂(n) = 0 for every n in zeroList
    sel_pos574F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck574F
open MonskyCheck MonskyFast

def zeroList : List Nat := [114602, 114603, 114609, 114618, 114626, 114627, 114634, 114643, 114657, 114659, 114665, 114666, 114682, 114691, 114697, 114698, 114706, 114707, 114715, 114722, 114731, 114739, 114746, 114747, 114753, 114754, 114762, 114770, 114771, 114778, 114779, 114785, 114794]
def posList : List (Nat × Nat) := [(114601, 2), (114605, 3), (114607, 3), (114610, 2), (114613, 1), (114614, 1), (114617, 2), (114619, 2), (114621, 1), (114622, 3), (114623, 1), (114629, 1), (114630, 1), (114631, 1), (114635, 2), (114637, 1), (114639, 1), (114641, 2), (114645, 1), (114646, 1), (114647, 1), (114649, 2), (114653, 1), (114654, 3), (114655, 1), (114658, 2), (114661, 1), (114662, 1), (114663, 3), (114667, 2), (114670, 1), (114671, 1), (114673, 2), (114674, 2), (114677, 3), (114679, 1), (114681, 2), (114683, 2), (114685, 1), (114686, 1), (114689, 2), (114690, 2), (114693, 1), (114694, 1), (114695, 1), (114699, 2), (114701, 1), (114702, 1), (114703, 1), (114710, 1), (114711, 1), (114713, 2), (114717, 1), (114718, 3), (114719, 1), (114721, 2), (114726, 1), (114727, 1), (114729, 2), (114730, 2), (114734, 1), (114735, 1), (114737, 2), (114738, 2), (114742, 1), (114743, 1), (114745, 2), (114749, 1), (114755, 2), (114757, 1), (114761, 2), (114763, 2), (114765, 1), (114766, 1), (114767, 3), (114769, 2), (114773, 1), (114774, 1), (114781, 1), (114782, 1), (114783, 1), (114787, 2), (114789, 1), (114790, 1), (114791, 1), (114797, 1), (114799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero574F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos574F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck574F

#print axioms MonskyCheck574F.sel_zero574F
#print axioms MonskyCheck574F.sel_pos574F
