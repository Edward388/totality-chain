/-
  bsd/MonskyCheck633F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 126401 ≤ n ≤ 126600, the lists of
  bsd/MonskyCheck633, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero633F   s₂(n) = 0 for every n in zeroList
    sel_pos633F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck633F
open MonskyCheck MonskyFast

def zeroList : List Nat := [126401, 126402, 126409, 126411, 126417, 126426, 126435, 126442, 126443, 126451, 126458, 126466, 126467, 126489, 126491, 126499, 126506, 126515, 126521, 126530, 126537, 126538, 126539, 126547, 126553, 126554, 126555, 126561, 126563, 126570, 126577, 126578, 126586, 126587, 126595]
def posList : List (Nat × Nat) := [(126403, 2), (126406, 1), (126407, 1), (126410, 2), (126413, 1), (126415, 1), (126418, 2), (126419, 2), (126421, 1), (126422, 1), (126427, 2), (126429, 1), (126430, 1), (126433, 2), (126434, 2), (126437, 1), (126438, 1), (126439, 1), (126446, 3), (126447, 1), (126449, 2), (126453, 1), (126454, 1), (126455, 1), (126457, 2), (126461, 1), (126462, 1), (126463, 1), (126465, 2), (126470, 1), (126471, 1), (126473, 2), (126474, 2), (126478, 1), (126479, 3), (126481, 2), (126482, 2), (126483, 2), (126485, 3), (126487, 1), (126490, 2), (126493, 1), (126494, 1), (126497, 2), (126498, 2), (126501, 1), (126502, 3), (126503, 3), (126505, 2), (126507, 2), (126509, 3), (126510, 1), (126511, 1), (126517, 1), (126519, 1), (126523, 2), (126526, 1), (126527, 1), (126529, 2), (126533, 1), (126534, 1), (126535, 1), (126541, 1), (126542, 1), (126543, 1), (126545, 2), (126546, 2), (126551, 1), (126557, 1), (126559, 1), (126562, 2), (126565, 1), (126569, 2), (126571, 2), (126573, 1), (126574, 3), (126579, 2), (126583, 1), (126589, 1), (126590, 1), (126591, 1), (126593, 2), (126597, 1), (126598, 1), (126599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero633F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos633F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck633F

#print axioms MonskyCheck633F.sel_zero633F
#print axioms MonskyCheck633F.sel_pos633F
