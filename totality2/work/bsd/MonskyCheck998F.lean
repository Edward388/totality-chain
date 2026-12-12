/-
  bsd/MonskyCheck998F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 199401 ≤ n ≤ 199600, the lists of
  bsd/MonskyCheck998, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero998F   s₂(n) = 0 for every n in zeroList
    sel_pos998F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck998F
open MonskyCheck MonskyFast

def zeroList : List Nat := [199401, 199402, 199403, 199409, 199411, 199418, 199419, 199434, 199435, 199441, 199443, 199451, 199459, 199465, 199466, 199473, 199474, 199481, 199482, 199483, 199490, 199491, 199497, 199499, 199506, 199513, 199514, 199515, 199523, 199531, 199554, 199555, 199562, 199569, 199570, 199585, 199594]
def posList : List (Nat × Nat) := [(199405, 1), (199406, 1), (199407, 3), (199414, 1), (199415, 1), (199417, 2), (199421, 1), (199423, 3), (199426, 2), (199427, 2), (199429, 1), (199437, 1), (199438, 1), (199442, 2), (199445, 1), (199446, 1), (199447, 1), (199453, 1), (199454, 1), (199455, 1), (199457, 2), (199461, 1), (199462, 1), (199463, 1), (199469, 1), (199470, 1), (199471, 1), (199477, 1), (199478, 3), (199486, 3), (199487, 1), (199489, 2), (199493, 1), (199495, 1), (199498, 2), (199501, 1), (199502, 3), (199505, 2), (199507, 2), (199509, 3), (199510, 1), (199511, 3), (199517, 1), (199518, 1), (199519, 1), (199522, 2), (199526, 3), (199527, 1), (199533, 1), (199534, 1), (199535, 1), (199537, 2), (199538, 2), (199541, 3), (199542, 1), (199543, 3), (199545, 2), (199546, 2), (199547, 2), (199549, 1), (199551, 1), (199553, 2), (199558, 1), (199559, 1), (199561, 2), (199563, 2), (199565, 1), (199567, 1), (199571, 2), (199573, 1), (199574, 1), (199578, 2), (199579, 2), (199581, 1), (199582, 1), (199583, 1), (199586, 2), (199587, 2), (199590, 1), (199591, 3), (199595, 2), (199597, 1), (199598, 1), (199599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero998F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos998F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck998F

#print axioms MonskyCheck998F.sel_zero998F
#print axioms MonskyCheck998F.sel_pos998F
