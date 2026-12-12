/-
  bsd/MonskyCheck228F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 45401 ≤ n ≤ 45600, the lists of
  bsd/MonskyCheck228, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero228F   s₂(n) = 0 for every n in zeroList
    sel_pos228F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck228F
open MonskyCheck MonskyFast

def zeroList : List Nat := [45401, 45402, 45403, 45409, 45410, 45411, 45417, 45418, 45427, 45434, 45435, 45457, 45465, 45467, 45482, 45483, 45489, 45490, 45491, 45506, 45507, 45514, 45515, 45523, 45529, 45537, 45546, 45555, 45561, 45562, 45571, 45578, 45587]
def posList : List (Nat × Nat) := [(45406, 3), (45407, 3), (45413, 1), (45415, 3), (45419, 2), (45421, 3), (45422, 1), (45426, 2), (45429, 1), (45430, 1), (45431, 1), (45433, 2), (45437, 1), (45438, 1), (45439, 1), (45442, 2), (45443, 2), (45445, 3), (45446, 1), (45447, 1), (45449, 2), (45451, 2), (45453, 1), (45454, 1), (45455, 1), (45458, 2), (45462, 1), (45463, 1), (45466, 2), (45469, 3), (45470, 1), (45471, 1), (45473, 2), (45474, 2), (45478, 1), (45479, 1), (45481, 2), (45485, 1), (45487, 1), (45493, 1), (45497, 2), (45498, 2), (45499, 2), (45501, 1), (45502, 1), (45503, 1), (45505, 2), (45509, 3), (45510, 1), (45511, 3), (45517, 1), (45518, 1), (45519, 1), (45526, 3), (45527, 1), (45530, 2), (45533, 1), (45534, 1), (45535, 1), (45538, 2), (45539, 2), (45541, 1), (45542, 1), (45543, 1), (45545, 2), (45547, 2), (45551, 1), (45553, 2), (45554, 2), (45557, 1), (45559, 1), (45563, 2), (45565, 3), (45566, 1), (45569, 2), (45573, 1), (45574, 1), (45577, 2), (45579, 2), (45581, 1), (45582, 1), (45583, 1), (45586, 2), (45589, 1), (45590, 1), (45591, 1), (45593, 2), (45595, 2), (45597, 1), (45598, 3), (45599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero228F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos228F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck228F

#print axioms MonskyCheck228F.sel_zero228F
#print axioms MonskyCheck228F.sel_pos228F
