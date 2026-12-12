/-
  bsd/MonskyCheck123F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 24401 ≤ n ≤ 24600, the lists of
  bsd/MonskyCheck123, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero123F   s₂(n) = 0 for every n in zeroList
    sel_pos123F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck123F
open MonskyCheck MonskyFast

def zeroList : List Nat := [24418, 24419, 24427, 24434, 24441, 24443, 24466, 24499, 24506, 24513, 24515, 24523, 24529, 24531, 24537, 24538, 24539, 24546, 24547, 24553, 24554, 24555, 24571, 24585, 24586, 24587, 24594]
def posList : List (Nat × Nat) := [(24401, 2), (24403, 2), (24405, 1), (24406, 1), (24407, 1), (24409, 2), (24410, 2), (24411, 2), (24413, 1), (24414, 3), (24415, 1), (24421, 1), (24422, 1), (24423, 1), (24429, 1), (24430, 1), (24431, 1), (24433, 2), (24437, 1), (24438, 1), (24439, 1), (24445, 3), (24446, 1), (24447, 1), (24449, 2), (24454, 1), (24455, 1), (24457, 2), (24458, 2), (24459, 2), (24461, 1), (24463, 1), (24465, 2), (24467, 2), (24469, 1), (24470, 1), (24473, 2), (24474, 2), (24477, 1), (24478, 1), (24479, 1), (24481, 2), (24482, 2), (24483, 2), (24485, 1), (24486, 1), (24487, 3), (24490, 2), (24491, 2), (24493, 1), (24494, 1), (24495, 1), (24497, 2), (24501, 1), (24502, 1), (24503, 1), (24509, 1), (24510, 1), (24511, 1), (24514, 2), (24517, 1), (24518, 1), (24519, 1), (24521, 4), (24522, 2), (24526, 1), (24527, 1), (24530, 2), (24533, 1), (24535, 1), (24541, 1), (24542, 1), (24545, 2), (24551, 1), (24557, 3), (24558, 1), (24559, 3), (24562, 2), (24566, 1), (24567, 1), (24569, 2), (24573, 1), (24574, 1), (24577, 2), (24578, 2), (24581, 1), (24582, 1), (24583, 1), (24589, 1), (24590, 1), (24591, 1), (24593, 2), (24595, 2), (24599, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero123F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos123F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck123F

#print axioms MonskyCheck123F.sel_zero123F
#print axioms MonskyCheck123F.sel_pos123F
