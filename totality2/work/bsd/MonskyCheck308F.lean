/-
  bsd/MonskyCheck308F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 61401 ≤ n ≤ 61600, the lists of
  bsd/MonskyCheck308, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero308F   s₂(n) = 0 for every n in zeroList
    sel_pos308F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck308F
open MonskyCheck MonskyFast

def zeroList : List Nat := [61401, 61403, 61410, 61419, 61427, 61435, 61449, 61451, 61458, 61465, 61466, 61467, 61483, 61498, 61507, 61514, 61521, 61522, 61523, 61530, 61531, 61538, 61539, 61546, 61547, 61554, 61555, 61562, 61570, 61577, 61586, 61595]
def posList : List (Nat × Nat) := [(61402, 2), (61405, 3), (61406, 1), (61409, 2), (61411, 2), (61413, 1), (61414, 1), (61415, 1), (61417, 2), (61418, 2), (61421, 3), (61422, 1), (61423, 3), (61426, 2), (61429, 1), (61430, 1), (61431, 1), (61433, 2), (61437, 1), (61438, 1), (61439, 1), (61441, 2), (61442, 2), (61445, 3), (61447, 1), (61453, 1), (61454, 1), (61455, 1), (61457, 2), (61459, 2), (61462, 1), (61463, 1), (61469, 1), (61471, 1), (61473, 2), (61474, 2), (61477, 3), (61478, 3), (61481, 2), (61482, 2), (61485, 1), (61486, 1), (61487, 1), (61489, 4), (61490, 2), (61491, 2), (61493, 1), (61494, 1), (61499, 2), (61501, 1), (61502, 3), (61503, 1), (61505, 2), (61509, 1), (61510, 1), (61511, 1), (61513, 4), (61517, 1), (61518, 1), (61519, 1), (61526, 1), (61527, 1), (61529, 2), (61534, 1), (61535, 3), (61537, 2), (61541, 1), (61543, 1), (61545, 2), (61549, 1), (61553, 2), (61558, 1), (61559, 1), (61561, 2), (61563, 2), (61565, 1), (61566, 1), (61567, 1), (61571, 2), (61573, 1), (61574, 3), (61579, 2), (61581, 1), (61582, 1), (61583, 1), (61585, 2), (61590, 1), (61591, 3), (61594, 2), (61597, 1), (61598, 1), (61599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero308F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos308F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck308F

#print axioms MonskyCheck308F.sel_zero308F
#print axioms MonskyCheck308F.sel_pos308F
