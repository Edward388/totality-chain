/-
  bsd/MonskyCheck458F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 91401 ≤ n ≤ 91600, the lists of
  bsd/MonskyCheck458, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero458F   s₂(n) = 0 for every n in zeroList
    sel_pos458F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck458F
open MonskyCheck MonskyFast

def zeroList : List Nat := [91401, 91409, 91411, 91418, 91427, 91435, 91442, 91443, 91451, 91459, 91465, 91466, 91473, 91481, 91482, 91491, 91497, 91498, 91499, 91507, 91514, 91515, 91522, 91523, 91538, 91547, 91553, 91554, 91561, 91562, 91569, 91570, 91571, 91595]
def posList : List (Nat × Nat) := [(91402, 2), (91403, 2), (91405, 3), (91406, 1), (91407, 1), (91410, 2), (91414, 1), (91415, 1), (91417, 4), (91419, 2), (91421, 1), (91423, 1), (91426, 2), (91430, 3), (91433, 2), (91437, 1), (91438, 1), (91439, 1), (91441, 2), (91445, 3), (91446, 3), (91447, 1), (91453, 1), (91454, 1), (91455, 1), (91457, 2), (91461, 1), (91462, 1), (91463, 1), (91469, 1), (91470, 3), (91471, 1), (91474, 2), (91477, 3), (91478, 1), (91479, 1), (91486, 1), (91487, 1), (91489, 2), (91490, 2), (91493, 1), (91495, 3), (91501, 1), (91502, 1), (91505, 2), (91506, 2), (91509, 1), (91510, 1), (91511, 1), (91513, 2), (91518, 1), (91519, 1), (91526, 1), (91527, 1), (91529, 2), (91531, 2), (91533, 1), (91534, 1), (91535, 1), (91537, 2), (91541, 1), (91542, 3), (91543, 3), (91545, 2), (91546, 2), (91549, 1), (91551, 1), (91555, 2), (91558, 1), (91559, 1), (91563, 2), (91565, 1), (91567, 1), (91573, 1), (91574, 3), (91577, 2), (91578, 2), (91579, 2), (91582, 1), (91583, 1), (91585, 2), (91586, 2), (91587, 2), (91589, 1), (91590, 1), (91591, 1), (91594, 2), (91599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero458F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos458F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck458F

#print axioms MonskyCheck458F.sel_zero458F
#print axioms MonskyCheck458F.sel_pos458F
