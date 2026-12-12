/-
  bsd/MonskyCheck334F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 66601 ≤ n ≤ 66800, the lists of
  bsd/MonskyCheck334, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero334F   s₂(n) = 0 for every n in zeroList
    sel_pos334F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck334F
open MonskyCheck MonskyFast

def zeroList : List Nat := [66602, 66610, 66611, 66634, 66635, 66643, 66651, 66657, 66666, 66674, 66683, 66698, 66705, 66707, 66714, 66730, 66731, 66737, 66739, 66745, 66747, 66763, 66770, 66777, 66778, 66779, 66786]
def posList : List (Nat × Nat) := [(66601, 2), (66605, 1), (66606, 1), (66607, 1), (66613, 3), (66614, 3), (66615, 3), (66617, 2), (66619, 2), (66621, 1), (66622, 1), (66623, 3), (66626, 2), (66629, 1), (66630, 1), (66631, 1), (66633, 2), (66637, 3), (66638, 1), (66639, 3), (66641, 2), (66642, 2), (66646, 1), (66647, 3), (66649, 2), (66653, 1), (66655, 1), (66658, 2), (66659, 2), (66661, 1), (66662, 1), (66665, 2), (66667, 2), (66669, 3), (66670, 1), (66673, 2), (66677, 1), (66678, 3), (66679, 1), (66682, 2), (66685, 1), (66686, 1), (66687, 1), (66691, 2), (66693, 1), (66694, 1), (66695, 1), (66697, 2), (66701, 1), (66702, 1), (66703, 1), (66706, 2), (66709, 1), (66710, 1), (66711, 3), (66713, 2), (66715, 2), (66718, 1), (66719, 3), (66721, 2), (66722, 4), (66723, 2), (66727, 1), (66729, 2), (66733, 1), (66734, 1), (66741, 1), (66742, 3), (66743, 3), (66746, 2), (66749, 1), (66751, 1), (66754, 2), (66757, 3), (66758, 1), (66761, 2), (66765, 1), (66766, 1), (66767, 1), (66769, 2), (66773, 1), (66774, 1), (66781, 1), (66782, 1), (66783, 1), (66790, 1), (66791, 1), (66793, 4), (66794, 2), (66795, 2), (66797, 1), (66799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero334F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos334F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck334F

#print axioms MonskyCheck334F.sel_zero334F
#print axioms MonskyCheck334F.sel_pos334F
