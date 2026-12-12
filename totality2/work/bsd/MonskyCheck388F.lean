/-
  bsd/MonskyCheck388F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 77401 ≤ n ≤ 77600, the lists of
  bsd/MonskyCheck388, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero388F   s₂(n) = 0 for every n in zeroList
    sel_pos388F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck388F
open MonskyCheck MonskyFast

def zeroList : List Nat := [77410, 77411, 77419, 77435, 77441, 77442, 77451, 77457, 77459, 77467, 77473, 77482, 77491, 77498, 77505, 77506, 77514, 77522, 77523, 77529, 77530, 77538, 77563, 77570, 77578, 77579, 77585, 77587, 77595]
def posList : List (Nat × Nat) := [(77401, 2), (77403, 2), (77405, 1), (77406, 1), (77407, 1), (77413, 1), (77414, 1), (77415, 1), (77417, 2), (77421, 1), (77422, 1), (77423, 1), (77426, 2), (77429, 1), (77430, 1), (77431, 1), (77433, 2), (77434, 2), (77437, 1), (77438, 3), (77439, 1), (77443, 2), (77446, 1), (77447, 1), (77449, 2), (77453, 1), (77455, 1), (77458, 2), (77461, 1), (77462, 3), (77465, 2), (77466, 2), (77470, 1), (77471, 1), (77474, 2), (77477, 1), (77478, 1), (77479, 1), (77483, 2), (77485, 1), (77486, 3), (77487, 1), (77489, 2), (77493, 1), (77494, 1), (77495, 3), (77497, 2), (77501, 1), (77502, 1), (77503, 3), (77507, 2), (77509, 1), (77510, 1), (77511, 1), (77513, 2), (77515, 2), (77519, 1), (77521, 2), (77527, 1), (77531, 2), (77533, 1), (77534, 1), (77537, 2), (77539, 2), (77541, 1), (77542, 3), (77543, 1), (77545, 2), (77546, 2), (77547, 2), (77549, 1), (77551, 1), (77554, 2), (77555, 2), (77557, 1), (77558, 1), (77559, 1), (77565, 1), (77566, 1), (77569, 2), (77573, 1), (77574, 1), (77577, 2), (77581, 1), (77582, 1), (77583, 1), (77586, 2), (77590, 1), (77591, 1), (77593, 2), (77594, 2), (77597, 1), (77599, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero388F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos388F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck388F

#print axioms MonskyCheck388F.sel_zero388F
#print axioms MonskyCheck388F.sel_pos388F
