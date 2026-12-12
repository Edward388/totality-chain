/-
  bsd/MonskyCheck349F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 69601 ≤ n ≤ 69800, the lists of
  bsd/MonskyCheck349, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero349F   s₂(n) = 0 for every n in zeroList
    sel_pos349F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck349F
open MonskyCheck MonskyFast

def zeroList : List Nat := [69601, 69602, 69603, 69609, 69617, 69618, 69634, 69641, 69658, 69681, 69689, 69690, 69691, 69715, 69722, 69739, 69746, 69747, 69753, 69754, 69755, 69763, 69770, 69778, 69779]
def posList : List (Nat × Nat) := [(69605, 3), (69607, 3), (69610, 2), (69611, 2), (69613, 1), (69614, 1), (69619, 2), (69621, 1), (69622, 1), (69623, 1), (69626, 2), (69627, 2), (69630, 1), (69631, 1), (69635, 2), (69637, 1), (69638, 1), (69639, 1), (69643, 2), (69645, 1), (69646, 1), (69647, 1), (69653, 1), (69654, 1), (69655, 1), (69657, 2), (69659, 2), (69661, 1), (69662, 1), (69663, 1), (69665, 2), (69666, 2), (69667, 4), (69670, 1), (69671, 1), (69674, 2), (69677, 1), (69679, 1), (69682, 2), (69683, 2), (69685, 1), (69686, 1), (69693, 1), (69694, 1), (69695, 1), (69697, 2), (69698, 2), (69699, 2), (69701, 1), (69702, 3), (69703, 1), (69706, 2), (69707, 2), (69709, 1), (69710, 1), (69711, 1), (69713, 2), (69717, 1), (69718, 3), (69719, 1), (69721, 4), (69726, 1), (69729, 2), (69730, 2), (69731, 2), (69733, 3), (69734, 1), (69735, 1), (69737, 2), (69738, 2), (69742, 1), (69743, 1), (69745, 2), (69749, 1), (69751, 1), (69757, 1), (69758, 1), (69761, 2), (69762, 2), (69765, 1), (69766, 1), (69767, 1), (69769, 2), (69771, 2), (69773, 1), (69774, 1), (69781, 1), (69782, 3), (69783, 1), (69785, 2), (69787, 2), (69789, 1), (69790, 1), (69791, 1), (69793, 2), (69794, 2), (69798, 1), (69799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero349F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos349F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck349F

#print axioms MonskyCheck349F.sel_zero349F
#print axioms MonskyCheck349F.sel_pos349F
