/-
  bsd/MonskyCheck428F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 85401 ≤ n ≤ 85600, the lists of
  bsd/MonskyCheck428, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero428F   s₂(n) = 0 for every n in zeroList
    sel_pos428F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck428F
open MonskyCheck MonskyFast

def zeroList : List Nat := [85402, 85411, 85418, 85427, 85434, 85435, 85441, 85449, 85451, 85458, 85459, 85466, 85490, 85497, 85498, 85499, 85506, 85507, 85521, 85522, 85523, 85530, 85531, 85538, 85546, 85562, 85569, 85571, 85578, 85587, 85593, 85594, 85595]
def posList : List (Nat × Nat) := [(85403, 2), (85405, 1), (85406, 1), (85409, 2), (85413, 1), (85414, 1), (85415, 1), (85417, 2), (85421, 1), (85422, 1), (85423, 1), (85429, 1), (85430, 1), (85431, 1), (85433, 2), (85438, 1), (85439, 1), (85442, 2), (85443, 2), (85445, 1), (85447, 1), (85453, 1), (85454, 1), (85457, 4), (85461, 1), (85462, 1), (85463, 3), (85465, 2), (85467, 2), (85469, 1), (85470, 3), (85471, 3), (85474, 2), (85477, 1), (85478, 1), (85479, 1), (85481, 2), (85483, 2), (85485, 1), (85486, 1), (85487, 1), (85489, 2), (85493, 1), (85494, 1), (85495, 1), (85501, 3), (85502, 1), (85503, 1), (85510, 1), (85511, 1), (85513, 2), (85515, 2), (85517, 1), (85519, 1), (85526, 1), (85533, 1), (85534, 1), (85535, 1), (85537, 2), (85539, 2), (85541, 1), (85542, 1), (85543, 1), (85549, 1), (85551, 1), (85553, 2), (85555, 2), (85558, 1), (85559, 1), (85561, 2), (85565, 3), (85566, 1), (85567, 3), (85570, 2), (85573, 1), (85574, 1), (85577, 2), (85579, 2), (85582, 3), (85585, 2), (85586, 2), (85589, 1), (85591, 1), (85597, 1), (85598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero428F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos428F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck428F

#print axioms MonskyCheck428F.sel_zero428F
#print axioms MonskyCheck428F.sel_pos428F
