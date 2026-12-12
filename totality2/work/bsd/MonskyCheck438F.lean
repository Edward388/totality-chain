/-
  bsd/MonskyCheck438F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 87401 ≤ n ≤ 87600, the lists of
  bsd/MonskyCheck438, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero438F   s₂(n) = 0 for every n in zeroList
    sel_pos438F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck438F
open MonskyCheck MonskyFast

def zeroList : List Nat := [87402, 87403, 87410, 87427, 87434, 87441, 87443, 87457, 87459, 87466, 87482, 87490, 87491, 87497, 87505, 87513, 87522, 87523, 87530, 87537, 87538, 87539, 87547, 87562, 87569, 87571, 87578, 87587, 87593]
def posList : List (Nat × Nat) := [(87401, 2), (87405, 1), (87406, 1), (87407, 1), (87409, 2), (87411, 2), (87413, 1), (87414, 1), (87415, 1), (87418, 2), (87419, 2), (87421, 1), (87422, 1), (87423, 1), (87429, 3), (87430, 1), (87431, 1), (87433, 2), (87437, 1), (87438, 1), (87439, 1), (87442, 2), (87445, 3), (87446, 1), (87447, 1), (87449, 2), (87454, 1), (87455, 1), (87458, 2), (87461, 1), (87463, 1), (87467, 2), (87469, 1), (87470, 1), (87473, 2), (87474, 2), (87477, 1), (87478, 1), (87479, 3), (87481, 2), (87485, 1), (87486, 1), (87487, 3), (87493, 3), (87494, 1), (87495, 1), (87499, 2), (87501, 1), (87502, 1), (87503, 1), (87506, 2), (87509, 1), (87510, 1), (87511, 1), (87515, 2), (87517, 1), (87518, 1), (87519, 1), (87521, 2), (87526, 1), (87527, 1), (87529, 2), (87531, 2), (87533, 3), (87535, 1), (87541, 1), (87545, 2), (87546, 2), (87549, 1), (87551, 1), (87553, 2), (87554, 2), (87555, 2), (87557, 1), (87558, 3), (87559, 1), (87565, 1), (87566, 1), (87573, 1), (87574, 1), (87577, 2), (87581, 3), (87582, 1), (87583, 1), (87585, 2), (87586, 2), (87589, 1), (87590, 1), (87591, 1), (87594, 2), (87595, 2), (87598, 1), (87599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero438F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos438F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck438F

#print axioms MonskyCheck438F.sel_zero438F
#print axioms MonskyCheck438F.sel_pos438F
