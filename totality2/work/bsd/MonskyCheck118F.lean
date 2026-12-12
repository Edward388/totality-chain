/-
  bsd/MonskyCheck118F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 23401 ≤ n ≤ 23600, the lists of
  bsd/MonskyCheck118, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero118F   s₂(n) = 0 for every n in zeroList
    sel_pos118F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck118F
open MonskyCheck MonskyFast

def zeroList : List Nat := [23402, 23403, 23410, 23411, 23419, 23433, 23434, 23441, 23442, 23443, 23449, 23451, 23458, 23459, 23467, 23482, 23489, 23505, 23514, 23515, 23521, 23522, 23523, 23530, 23531, 23538, 23539, 23546, 23555, 23563, 23570, 23577, 23578, 23586]
def posList : List (Nat × Nat) := [(23401, 2), (23405, 3), (23406, 1), (23407, 3), (23413, 1), (23414, 1), (23415, 1), (23417, 2), (23421, 1), (23423, 1), (23426, 2), (23429, 1), (23430, 1), (23431, 1), (23435, 2), (23437, 1), (23438, 1), (23439, 3), (23446, 3), (23447, 1), (23453, 1), (23455, 1), (23457, 2), (23461, 1), (23462, 1), (23466, 2), (23469, 1), (23470, 1), (23473, 2), (23477, 3), (23478, 1), (23479, 1), (23483, 2), (23485, 1), (23486, 1), (23487, 1), (23493, 1), (23494, 1), (23495, 1), (23497, 2), (23498, 2), (23501, 1), (23502, 1), (23503, 1), (23506, 2), (23507, 2), (23509, 1), (23510, 1), (23511, 1), (23513, 2), (23518, 1), (23519, 1), (23527, 3), (23529, 2), (23533, 3), (23537, 2), (23541, 1), (23542, 1), (23543, 1), (23545, 2), (23547, 2), (23549, 1), (23551, 1), (23554, 2), (23557, 1), (23558, 1), (23559, 1), (23561, 2), (23565, 1), (23566, 1), (23567, 1), (23573, 1), (23574, 1), (23579, 2), (23581, 1), (23582, 1), (23583, 1), (23585, 4), (23587, 2), (23590, 1), (23591, 1), (23593, 2), (23594, 2), (23597, 1), (23599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero118F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos118F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck118F

#print axioms MonskyCheck118F.sel_zero118F
#print axioms MonskyCheck118F.sel_pos118F
