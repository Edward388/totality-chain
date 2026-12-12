/-
  bsd/MonskyCheck179F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 35601 ≤ n ≤ 35800, the lists of
  bsd/MonskyCheck179, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero179F   s₂(n) = 0 for every n in zeroList
    sel_pos179F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck179F
open MonskyCheck MonskyFast

def zeroList : List Nat := [35601, 35603, 35610, 35611, 35618, 35634, 35635, 35665, 35674, 35690, 35691, 35697, 35698, 35706, 35707, 35715, 35722, 35731, 35745, 35746, 35747, 35754, 35761, 35763, 35769, 35771, 35777, 35778, 35779, 35786, 35794]
def posList : List (Nat × Nat) := [(35602, 2), (35605, 3), (35606, 3), (35607, 1), (35609, 2), (35614, 1), (35615, 1), (35617, 2), (35619, 2), (35621, 1), (35626, 2), (35627, 2), (35629, 1), (35630, 1), (35633, 2), (35637, 1), (35638, 1), (35639, 1), (35641, 2), (35642, 2), (35645, 3), (35646, 1), (35647, 1), (35651, 2), (35653, 1), (35654, 1), (35655, 1), (35657, 2), (35661, 1), (35662, 1), (35663, 1), (35666, 2), (35669, 3), (35670, 1), (35671, 1), (35673, 2), (35677, 1), (35678, 1), (35679, 1), (35681, 2), (35682, 2), (35683, 2), (35686, 1), (35687, 1), (35689, 4), (35693, 1), (35699, 2), (35701, 1), (35702, 1), (35705, 2), (35709, 1), (35710, 1), (35711, 1), (35713, 2), (35714, 2), (35717, 1), (35718, 3), (35719, 3), (35723, 2), (35726, 1), (35727, 1), (35729, 2), (35733, 1), (35734, 1), (35735, 1), (35737, 2), (35738, 2), (35741, 1), (35742, 1), (35743, 1), (35749, 1), (35751, 1), (35753, 2), (35755, 2), (35758, 1), (35759, 1), (35762, 2), (35765, 1), (35767, 3), (35773, 1), (35774, 3), (35781, 1), (35782, 1), (35783, 1), (35785, 2), (35787, 2), (35789, 3), (35790, 1), (35791, 1), (35795, 2), (35797, 1), (35798, 1), (35799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero179F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos179F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck179F

#print axioms MonskyCheck179F.sel_zero179F
#print axioms MonskyCheck179F.sel_pos179F
