/-
  bsd/MonskyCheck398F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 79401 ≤ n ≤ 79600, the lists of
  bsd/MonskyCheck398, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero398F   s₂(n) = 0 for every n in zeroList
    sel_pos398F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck398F
open MonskyCheck MonskyFast

def zeroList : List Nat := [79409, 79411, 79418, 79427, 79435, 79451, 79458, 79459, 79465, 79466, 79467, 79473, 79482, 79490, 79498, 79514, 79521, 79529, 79531, 79539, 79545, 79546, 79553, 79554, 79555, 79562, 79563, 79570, 79579, 79585, 79586, 79593, 79594]
def posList : List (Nat × Nat) := [(79401, 2), (79403, 2), (79405, 3), (79406, 1), (79410, 2), (79413, 1), (79414, 1), (79415, 1), (79417, 2), (79419, 2), (79421, 1), (79422, 1), (79423, 1), (79426, 2), (79431, 1), (79433, 2), (79437, 1), (79438, 1), (79439, 1), (79441, 4), (79442, 2), (79445, 3), (79446, 1), (79447, 1), (79449, 2), (79453, 1), (79454, 1), (79455, 1), (79457, 2), (79462, 1), (79463, 1), (79469, 3), (79471, 1), (79474, 2), (79477, 1), (79481, 2), (79483, 2), (79485, 1), (79486, 1), (79487, 1), (79489, 2), (79491, 2), (79493, 1), (79494, 3), (79495, 1), (79499, 2), (79501, 1), (79502, 1), (79503, 1), (79505, 2), (79509, 1), (79510, 1), (79511, 1), (79513, 2), (79517, 1), (79518, 3), (79519, 1), (79522, 2), (79523, 2), (79526, 1), (79530, 2), (79534, 1), (79535, 1), (79537, 2), (79538, 2), (79541, 1), (79543, 3), (79547, 2), (79549, 1), (79557, 3), (79558, 1), (79559, 1), (79561, 2), (79565, 1), (79566, 1), (79567, 1), (79571, 2), (79573, 1), (79574, 3), (79577, 2), (79581, 1), (79582, 1), (79583, 3), (79589, 1), (79590, 1), (79591, 1), (79595, 2), (79597, 1), (79598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero398F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos398F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck398F

#print axioms MonskyCheck398F.sel_zero398F
#print axioms MonskyCheck398F.sel_pos398F
