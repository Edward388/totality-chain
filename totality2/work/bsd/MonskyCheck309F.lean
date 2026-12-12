/-
  bsd/MonskyCheck309F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 61601 ≤ n ≤ 61800, the lists of
  bsd/MonskyCheck309, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero309F   s₂(n) = 0 for every n in zeroList
    sel_pos309F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck309F
open MonskyCheck MonskyFast

def zeroList : List Nat := [61602, 61603, 61610, 61627, 61633, 61635, 61643, 61651, 61658, 61666, 61667, 61674, 61689, 61699, 61705, 61706, 61707, 61714, 61715, 61721, 61723, 61730, 61738, 61746, 61763, 61769, 61771, 61777, 61786, 61787, 61795]
def posList : List (Nat × Nat) := [(61601, 2), (61606, 1), (61607, 1), (61609, 2), (61611, 2), (61613, 1), (61615, 1), (61617, 2), (61618, 2), (61619, 2), (61621, 1), (61622, 1), (61626, 2), (61629, 1), (61630, 1), (61631, 1), (61634, 2), (61637, 1), (61638, 3), (61639, 1), (61645, 3), (61646, 1), (61647, 1), (61649, 2), (61653, 1), (61654, 1), (61655, 3), (61657, 2), (61661, 3), (61662, 1), (61663, 3), (61665, 2), (61669, 1), (61670, 1), (61671, 1), (61673, 2), (61678, 1), (61679, 1), (61681, 2), (61682, 2), (61683, 2), (61687, 1), (61690, 2), (61693, 3), (61694, 1), (61697, 2), (61698, 2), (61701, 1), (61702, 1), (61703, 1), (61709, 1), (61711, 1), (61717, 1), (61718, 1), (61719, 1), (61726, 1), (61727, 1), (61729, 2), (61733, 1), (61734, 1), (61735, 1), (61737, 2), (61739, 2), (61741, 1), (61742, 1), (61743, 1), (61745, 2), (61747, 2), (61751, 1), (61753, 2), (61754, 4), (61755, 2), (61757, 1), (61759, 1), (61761, 2), (61762, 2), (61765, 1), (61766, 3), (61770, 2), (61773, 1), (61774, 1), (61778, 2), (61779, 2), (61781, 1), (61782, 1), (61783, 3), (61790, 1), (61791, 1), (61793, 2), (61797, 1), (61799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero309F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos309F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck309F

#print axioms MonskyCheck309F.sel_zero309F
#print axioms MonskyCheck309F.sel_pos309F
