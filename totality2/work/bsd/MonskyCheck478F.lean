/-
  bsd/MonskyCheck478F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 95401 ≤ n ≤ 95600, the lists of
  bsd/MonskyCheck478, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero478F   s₂(n) = 0 for every n in zeroList
    sel_pos478F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck478F
open MonskyCheck MonskyFast

def zeroList : List Nat := [95402, 95411, 95419, 95434, 95435, 95442, 95443, 95451, 95457, 95458, 95459, 95466, 95467, 95482, 95483, 95491, 95498, 95505, 95507, 95513, 95514, 95515, 95521, 95523, 95529, 95530, 95531, 95538, 95539, 95563, 95577, 95579, 95585, 95586, 95594, 95595]
def posList : List (Nat × Nat) := [(95401, 2), (95405, 3), (95406, 1), (95407, 1), (95410, 2), (95413, 1), (95414, 3), (95415, 3), (95417, 2), (95421, 1), (95422, 1), (95423, 1), (95426, 2), (95429, 1), (95430, 1), (95431, 3), (95433, 2), (95437, 1), (95438, 1), (95439, 1), (95441, 2), (95446, 1), (95447, 1), (95449, 2), (95453, 3), (95455, 1), (95461, 1), (95462, 1), (95465, 2), (95470, 1), (95471, 1), (95473, 2), (95474, 2), (95477, 1), (95478, 3), (95479, 1), (95486, 1), (95487, 1), (95489, 2), (95493, 1), (95494, 1), (95495, 1), (95497, 2), (95502, 1), (95503, 1), (95509, 3), (95510, 1), (95511, 1), (95518, 1), (95519, 3), (95522, 2), (95527, 1), (95533, 1), (95534, 1), (95537, 2), (95541, 1), (95542, 1), (95543, 1), (95545, 2), (95546, 2), (95547, 2), (95549, 1), (95551, 1), (95554, 2), (95555, 2), (95557, 3), (95558, 1), (95559, 1), (95561, 2), (95565, 1), (95566, 1), (95567, 1), (95569, 2), (95570, 2), (95573, 1), (95574, 3), (95578, 2), (95581, 1), (95582, 1), (95583, 1), (95587, 2), (95591, 3), (95593, 2), (95597, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero478F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos478F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck478F

#print axioms MonskyCheck478F.sel_zero478F
#print axioms MonskyCheck478F.sel_pos478F
