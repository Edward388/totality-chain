/-
  bsd/MonskyCheck423F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 84401 ≤ n ≤ 84600, the lists of
  bsd/MonskyCheck423, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero423F   s₂(n) = 0 for every n in zeroList
    sel_pos423F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck423F
open MonskyCheck MonskyFast

def zeroList : List Nat := [84403, 84409, 84419, 84426, 84435, 84441, 84442, 84443, 84466, 84467, 84482, 84489, 84490, 84498, 84499, 84515, 84523, 84530, 84531, 84539, 84561, 84569, 84571, 84577, 84578, 84586, 84594, 84595]
def posList : List (Nat × Nat) := [(84401, 2), (84405, 1), (84406, 1), (84407, 1), (84410, 2), (84413, 1), (84414, 1), (84415, 1), (84417, 2), (84418, 2), (84421, 1), (84422, 3), (84423, 1), (84430, 1), (84431, 1), (84433, 2), (84434, 2), (84437, 1), (84439, 1), (84445, 3), (84446, 1), (84449, 2), (84451, 2), (84453, 1), (84454, 1), (84455, 1), (84457, 2), (84459, 2), (84461, 1), (84462, 1), (84463, 1), (84469, 1), (84470, 1), (84471, 1), (84473, 2), (84477, 1), (84478, 1), (84479, 3), (84481, 2), (84485, 1), (84486, 1), (84487, 1), (84491, 2), (84493, 1), (84494, 1), (84495, 1), (84497, 2), (84502, 1), (84503, 1), (84505, 2), (84506, 2), (84507, 2), (84509, 1), (84511, 1), (84513, 2), (84514, 2), (84517, 1), (84518, 1), (84521, 2), (84522, 2), (84526, 1), (84527, 1), (84529, 4), (84533, 1), (84534, 3), (84535, 3), (84538, 2), (84541, 3), (84542, 1), (84543, 1), (84545, 2), (84547, 2), (84549, 1), (84551, 1), (84553, 2), (84554, 2), (84557, 1), (84558, 1), (84559, 1), (84562, 2), (84563, 2), (84565, 3), (84566, 1), (84567, 1), (84570, 2), (84581, 3), (84583, 1), (84585, 2), (84587, 2), (84589, 1), (84590, 1), (84593, 2), (84597, 1), (84598, 1), (84599, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero423F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos423F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck423F

#print axioms MonskyCheck423F.sel_zero423F
#print axioms MonskyCheck423F.sel_pos423F
