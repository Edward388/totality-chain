/-
  bsd/MonskyCheck193F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 38401 ≤ n ≤ 38600, the lists of
  bsd/MonskyCheck193, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero193F   s₂(n) = 0 for every n in zeroList
    sel_pos193F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck193F
open MonskyCheck MonskyFast

def zeroList : List Nat := [38401, 38402, 38411, 38418, 38426, 38427, 38433, 38434, 38435, 38442, 38458, 38459, 38474, 38481, 38489, 38490, 38491, 38499, 38507, 38513, 38515, 38522, 38530, 38539, 38553, 38562, 38579, 38586, 38587]
def posList : List (Nat × Nat) := [(38405, 3), (38406, 1), (38407, 3), (38409, 2), (38410, 2), (38413, 1), (38414, 1), (38415, 3), (38417, 2), (38419, 2), (38422, 1), (38423, 1), (38429, 1), (38431, 1), (38438, 1), (38441, 2), (38443, 2), (38445, 1), (38446, 1), (38447, 1), (38449, 2), (38451, 2), (38453, 1), (38454, 1), (38455, 1), (38461, 1), (38462, 1), (38463, 1), (38467, 2), (38469, 1), (38470, 1), (38471, 1), (38473, 2), (38477, 3), (38479, 3), (38482, 2), (38483, 2), (38485, 1), (38486, 1), (38487, 1), (38494, 1), (38495, 1), (38497, 4), (38498, 2), (38501, 1), (38503, 1), (38505, 2), (38506, 2), (38509, 3), (38510, 1), (38517, 1), (38518, 1), (38519, 1), (38521, 2), (38523, 2), (38526, 1), (38527, 1), (38531, 2), (38533, 3), (38534, 1), (38535, 1), (38537, 2), (38541, 1), (38542, 3), (38543, 1), (38545, 2), (38546, 2), (38549, 1), (38551, 1), (38554, 2), (38555, 2), (38557, 1), (38558, 1), (38559, 1), (38561, 2), (38566, 3), (38567, 1), (38569, 2), (38570, 2), (38571, 2), (38573, 3), (38577, 2), (38578, 2), (38581, 3), (38582, 1), (38585, 2), (38589, 1), (38590, 1), (38591, 3), (38593, 2), (38594, 2), (38595, 2), (38597, 1), (38598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero193F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos193F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck193F

#print axioms MonskyCheck193F.sel_zero193F
#print axioms MonskyCheck193F.sel_pos193F
