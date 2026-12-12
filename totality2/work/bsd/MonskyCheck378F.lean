/-
  bsd/MonskyCheck378F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 75401 ≤ n ≤ 75600, the lists of
  bsd/MonskyCheck378, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero378F   s₂(n) = 0 for every n in zeroList
    sel_pos378F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck378F
open MonskyCheck MonskyFast

def zeroList : List Nat := [75403, 75410, 75419, 75434, 75435, 75441, 75442, 75451, 75458, 75482, 75489, 75490, 75498, 75499, 75506, 75507, 75513, 75514, 75522, 75530, 75531, 75538, 75539, 75554, 75561, 75562, 75563, 75571, 75594, 75595]
def posList : List (Nat × Nat) := [(75401, 2), (75405, 1), (75406, 1), (75407, 1), (75409, 2), (75413, 3), (75414, 1), (75415, 1), (75417, 2), (75418, 2), (75421, 1), (75422, 1), (75423, 1), (75426, 2), (75427, 2), (75430, 1), (75431, 1), (75433, 4), (75437, 1), (75439, 1), (75443, 2), (75445, 3), (75446, 1), (75453, 1), (75454, 3), (75455, 1), (75457, 2), (75459, 2), (75461, 1), (75462, 3), (75463, 1), (75466, 2), (75467, 2), (75469, 1), (75470, 1), (75471, 1), (75473, 2), (75477, 1), (75478, 1), (75479, 1), (75481, 2), (75485, 1), (75486, 1), (75487, 1), (75491, 2), (75493, 1), (75494, 1), (75495, 1), (75497, 4), (75502, 1), (75503, 1), (75505, 2), (75511, 1), (75515, 2), (75517, 3), (75518, 1), (75521, 2), (75523, 2), (75526, 3), (75527, 1), (75529, 2), (75533, 1), (75534, 1), (75535, 1), (75541, 1), (75542, 1), (75545, 4), (75547, 2), (75549, 1), (75551, 1), (75553, 2), (75557, 1), (75559, 1), (75565, 1), (75566, 1), (75567, 1), (75569, 2), (75570, 2), (75574, 1), (75577, 2), (75578, 2), (75579, 2), (75581, 1), (75583, 1), (75585, 2), (75586, 2), (75587, 2), (75589, 1), (75590, 1), (75593, 2), (75597, 1), (75598, 1), (75599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero378F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos378F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck378F

#print axioms MonskyCheck378F.sel_zero378F
#print axioms MonskyCheck378F.sel_pos378F
