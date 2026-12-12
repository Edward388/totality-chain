/-
  bsd/MonskyCheck278F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 55401 ≤ n ≤ 55600, the lists of
  bsd/MonskyCheck278, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero278F   s₂(n) = 0 for every n in zeroList
    sel_pos278F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck278F
open MonskyCheck MonskyFast

def zeroList : List Nat := [55401, 55402, 55403, 55409, 55410, 55411, 55427, 55435, 55442, 55459, 55466, 55482, 55483, 55490, 55491, 55497, 55498, 55499, 55513, 55515, 55523, 55537, 55546, 55547, 55561, 55562, 55563, 55569, 55570, 55578, 55579]
def posList : List (Nat × Nat) := [(55405, 1), (55406, 1), (55407, 1), (55414, 1), (55415, 1), (55417, 2), (55421, 3), (55423, 1), (55426, 2), (55429, 1), (55430, 1), (55433, 2), (55434, 2), (55437, 1), (55438, 1), (55439, 1), (55441, 2), (55443, 2), (55445, 1), (55446, 3), (55453, 1), (55454, 1), (55455, 1), (55457, 2), (55461, 1), (55462, 1), (55463, 1), (55465, 2), (55469, 1), (55471, 3), (55474, 2), (55477, 3), (55478, 1), (55479, 1), (55481, 2), (55486, 1), (55487, 1), (55489, 2), (55493, 1), (55495, 1), (55501, 1), (55502, 1), (55505, 2), (55507, 2), (55509, 1), (55510, 3), (55511, 1), (55514, 2), (55518, 1), (55519, 1), (55522, 2), (55526, 1), (55527, 1), (55529, 2), (55531, 2), (55533, 1), (55534, 1), (55535, 1), (55538, 2), (55541, 1), (55542, 1), (55543, 1), (55549, 3), (55551, 1), (55553, 2), (55554, 2), (55555, 4), (55558, 1), (55559, 1), (55565, 1), (55567, 1), (55571, 2), (55573, 1), (55574, 1), (55577, 2), (55581, 3), (55582, 1), (55583, 1), (55585, 2), (55586, 2), (55587, 2), (55589, 1), (55590, 1), (55591, 3), (55595, 2), (55597, 3), (55598, 1), (55599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero278F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos278F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck278F

#print axioms MonskyCheck278F.sel_zero278F
#print axioms MonskyCheck278F.sel_pos278F
