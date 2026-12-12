/-
  bsd/MonskyCheck208F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 41401 ≤ n ≤ 41600, the lists of
  bsd/MonskyCheck208, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero208F   s₂(n) = 0 for every n in zeroList
    sel_pos208F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck208F
open MonskyCheck MonskyFast

def zeroList : List Nat := [41401, 41410, 41411, 41417, 41419, 41426, 41433, 41434, 41435, 41442, 41443, 41458, 41459, 41467, 41473, 41483, 41491, 41498, 41505, 41507, 41514, 41522, 41523, 41529, 41530, 41531, 41539, 41545, 41546, 41547, 41569, 41570, 41577, 41578, 41579, 41587, 41594]
def posList : List (Nat × Nat) := [(41402, 2), (41403, 2), (41406, 1), (41407, 1), (41413, 1), (41414, 1), (41415, 1), (41421, 1), (41422, 1), (41423, 1), (41429, 1), (41430, 1), (41431, 1), (41437, 1), (41438, 1), (41439, 1), (41441, 2), (41446, 1), (41447, 3), (41449, 2), (41451, 2), (41453, 1), (41455, 1), (41457, 2), (41461, 1), (41462, 1), (41465, 2), (41466, 2), (41469, 3), (41470, 1), (41471, 3), (41474, 4), (41477, 1), (41478, 1), (41479, 1), (41482, 2), (41485, 1), (41486, 1), (41487, 1), (41489, 2), (41493, 1), (41494, 1), (41495, 1), (41497, 2), (41501, 1), (41502, 1), (41506, 2), (41509, 1), (41510, 1), (41511, 1), (41513, 2), (41518, 1), (41519, 1), (41521, 2), (41527, 1), (41533, 1), (41534, 1), (41537, 2), (41538, 2), (41541, 1), (41542, 1), (41543, 1), (41549, 1), (41551, 1), (41554, 2), (41555, 2), (41557, 1), (41558, 1), (41559, 1), (41561, 2), (41563, 2), (41565, 1), (41566, 3), (41567, 1), (41573, 1), (41581, 1), (41582, 3), (41583, 1), (41585, 2), (41586, 2), (41590, 1), (41591, 1), (41593, 2), (41595, 2), (41597, 1), (41599, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero208F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos208F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck208F

#print axioms MonskyCheck208F.sel_zero208F
#print axioms MonskyCheck208F.sel_pos208F
