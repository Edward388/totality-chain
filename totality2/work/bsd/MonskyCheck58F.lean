/-
  bsd/MonskyCheck58F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 11401 ≤ n ≤ 11600, the lists of
  bsd/MonskyCheck58, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero58F   s₂(n) = 0 for every n in zeroList
    sel_pos58F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck58F
open MonskyCheck MonskyFast

def zeroList : List Nat := [11402, 11409, 11410, 11411, 11418, 11419, 11426, 11427, 11433, 11434, 11435, 11442, 11443, 11451, 11459, 11467, 11482, 11483, 11490, 11491, 11498, 11499, 11506, 11507, 11514, 11530, 11537, 11546, 11553, 11554, 11561, 11562, 11570, 11579, 11585, 11586, 11587, 11594, 11595]
def posList : List (Nat × Nat) := [(11401, 2), (11405, 3), (11406, 1), (11407, 1), (11413, 1), (11414, 1), (11415, 1), (11422, 1), (11423, 1), (11429, 1), (11431, 3), (11437, 1), (11438, 1), (11441, 2), (11445, 1), (11446, 1), (11447, 1), (11453, 3), (11454, 1), (11455, 1), (11458, 2), (11461, 1), (11462, 3), (11463, 1), (11465, 2), (11469, 1), (11470, 1), (11471, 1), (11473, 2), (11474, 2), (11477, 1), (11478, 1), (11479, 1), (11481, 2), (11485, 1), (11486, 1), (11487, 1), (11489, 2), (11494, 1), (11497, 2), (11501, 1), (11503, 1), (11505, 2), (11509, 1), (11510, 1), (11513, 2), (11517, 1), (11518, 1), (11519, 1), (11521, 2), (11522, 2), (11523, 2), (11526, 1), (11527, 1), (11531, 2), (11533, 1), (11534, 3), (11535, 3), (11539, 2), (11541, 1), (11542, 1), (11543, 1), (11545, 2), (11549, 1), (11551, 1), (11555, 2), (11557, 1), (11558, 1), (11559, 1), (11563, 2), (11566, 1), (11567, 1), (11569, 2), (11571, 2), (11573, 1), (11577, 2), (11578, 2), (11581, 1), (11582, 1), (11589, 1), (11590, 1), (11591, 1), (11593, 2), (11597, 1), (11598, 1), (11599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero58F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos58F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck58F

#print axioms MonskyCheck58F.sel_zero58F
#print axioms MonskyCheck58F.sel_pos58F
