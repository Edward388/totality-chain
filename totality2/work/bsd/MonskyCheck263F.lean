/-
  bsd/MonskyCheck263F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 52401 ≤ n ≤ 52600, the lists of
  bsd/MonskyCheck263, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero263F   s₂(n) = 0 for every n in zeroList
    sel_pos263F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck263F
open MonskyCheck MonskyFast

def zeroList : List Nat := [52401, 52402, 52410, 52411, 52417, 52419, 52435, 52442, 52449, 52458, 52459, 52465, 52466, 52467, 52473, 52474, 52482, 52490, 52507, 52522, 52531, 52537, 52538, 52547, 52554, 52555, 52570, 52571, 52579, 52586, 52593, 52595]
def posList : List (Nat × Nat) := [(52403, 2), (52405, 1), (52406, 1), (52409, 2), (52413, 1), (52414, 3), (52415, 1), (52418, 2), (52421, 1), (52422, 3), (52423, 1), (52426, 2), (52427, 2), (52429, 1), (52431, 1), (52433, 2), (52437, 1), (52438, 1), (52439, 3), (52445, 1), (52446, 1), (52447, 1), (52451, 2), (52453, 1), (52454, 1), (52455, 1), (52457, 2), (52462, 3), (52463, 3), (52469, 1), (52471, 3), (52477, 1), (52478, 1), (52481, 2), (52483, 2), (52485, 1), (52486, 3), (52487, 1), (52489, 2), (52491, 2), (52493, 1), (52494, 3), (52495, 1), (52498, 2), (52499, 2), (52501, 1), (52502, 1), (52503, 1), (52505, 2), (52509, 1), (52510, 1), (52511, 1), (52513, 2), (52517, 1), (52518, 1), (52519, 1), (52521, 2), (52523, 2), (52526, 1), (52527, 1), (52529, 2), (52530, 2), (52534, 1), (52535, 1), (52539, 2), (52541, 1), (52543, 1), (52545, 2), (52546, 2), (52549, 1), (52553, 2), (52557, 1), (52558, 1), (52561, 2), (52562, 2), (52563, 2), (52565, 1), (52566, 3), (52567, 1), (52573, 1), (52574, 1), (52581, 1), (52582, 1), (52583, 1), (52585, 4), (52589, 1), (52590, 1), (52591, 1), (52594, 2), (52597, 1), (52599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero263F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos263F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck263F

#print axioms MonskyCheck263F.sel_zero263F
#print axioms MonskyCheck263F.sel_pos263F
