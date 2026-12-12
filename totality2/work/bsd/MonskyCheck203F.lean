/-
  bsd/MonskyCheck203F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 40401 ≤ n ≤ 40600, the lists of
  bsd/MonskyCheck203, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero203F   s₂(n) = 0 for every n in zeroList
    sel_pos203F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck203F
open MonskyCheck MonskyFast

def zeroList : List Nat := [40403, 40426, 40427, 40434, 40435, 40442, 40449, 40458, 40459, 40483, 40489, 40497, 40499, 40507, 40513, 40515, 40522, 40531, 40538, 40546, 40553, 40569, 40570, 40578, 40579, 40595]
def posList : List (Nat × Nat) := [(40402, 2), (40405, 3), (40406, 3), (40407, 1), (40409, 2), (40411, 2), (40413, 1), (40415, 1), (40417, 2), (40418, 2), (40421, 1), (40422, 1), (40423, 1), (40429, 1), (40430, 1), (40431, 1), (40433, 2), (40438, 1), (40439, 3), (40441, 2), (40443, 2), (40445, 3), (40447, 1), (40451, 2), (40453, 1), (40454, 1), (40457, 2), (40461, 1), (40462, 1), (40463, 1), (40465, 2), (40466, 2), (40467, 2), (40469, 1), (40470, 1), (40471, 1), (40477, 3), (40478, 1), (40479, 1), (40481, 2), (40485, 1), (40486, 1), (40487, 1), (40490, 2), (40493, 1), (40494, 1), (40495, 1), (40498, 2), (40501, 1), (40502, 3), (40503, 1), (40505, 2), (40506, 2), (40510, 1), (40511, 1), (40514, 2), (40517, 1), (40519, 1), (40521, 2), (40526, 1), (40529, 2), (40530, 2), (40533, 1), (40534, 1), (40537, 2), (40539, 2), (40541, 1), (40542, 1), (40543, 1), (40547, 2), (40549, 3), (40551, 1), (40555, 2), (40557, 1), (40558, 1), (40559, 1), (40561, 2), (40562, 2), (40565, 1), (40566, 1), (40567, 1), (40571, 2), (40573, 3), (40574, 1), (40577, 2), (40582, 1), (40583, 1), (40585, 2), (40586, 2), (40587, 2), (40589, 1), (40591, 1), (40593, 2), (40594, 2), (40597, 1), (40598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero203F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos203F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck203F

#print axioms MonskyCheck203F.sel_zero203F
#print axioms MonskyCheck203F.sel_pos203F
