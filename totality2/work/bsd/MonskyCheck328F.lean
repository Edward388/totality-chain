/-
  bsd/MonskyCheck328F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 65401 ≤ n ≤ 65600, the lists of
  bsd/MonskyCheck328, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero328F   s₂(n) = 0 for every n in zeroList
    sel_pos328F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck328F
open MonskyCheck MonskyFast

def zeroList : List Nat := [65402, 65409, 65411, 65418, 65419, 65427, 65433, 65434, 65435, 65442, 65474, 65482, 65483, 65489, 65491, 65498, 65499, 65505, 65507, 65514, 65515, 65530, 65531, 65539, 65553, 65555, 65563, 65569, 65577, 65578, 65579, 65587, 65594, 65595]
def posList : List (Nat × Nat) := [(65401, 2), (65405, 1), (65406, 1), (65407, 1), (65410, 2), (65413, 1), (65414, 1), (65417, 2), (65422, 3), (65423, 1), (65426, 2), (65429, 1), (65431, 1), (65437, 1), (65438, 1), (65441, 2), (65443, 2), (65445, 1), (65446, 1), (65447, 1), (65449, 2), (65451, 2), (65453, 1), (65454, 1), (65455, 3), (65458, 2), (65459, 2), (65462, 1), (65463, 1), (65465, 2), (65467, 2), (65469, 1), (65470, 1), (65471, 3), (65473, 2), (65477, 3), (65478, 1), (65479, 1), (65481, 2), (65485, 1), (65486, 1), (65487, 1), (65490, 2), (65494, 1), (65495, 1), (65497, 2), (65501, 1), (65503, 3), (65506, 2), (65509, 1), (65510, 1), (65517, 1), (65518, 1), (65519, 1), (65521, 2), (65523, 2), (65526, 1), (65527, 1), (65534, 1), (65535, 3), (65537, 2), (65541, 1), (65542, 1), (65543, 1), (65545, 2), (65546, 2), (65549, 1), (65551, 1), (65554, 2), (65557, 1), (65558, 1), (65561, 2), (65566, 1), (65567, 1), (65570, 2), (65571, 2), (65573, 1), (65581, 1), (65585, 2), (65586, 2), (65589, 1), (65590, 1), (65591, 1), (65593, 2), (65597, 1), (65599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero328F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos328F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck328F

#print axioms MonskyCheck328F.sel_zero328F
#print axioms MonskyCheck328F.sel_pos328F
