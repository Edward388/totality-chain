/-
  bsd/MonskyCheck73F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 14401 ≤ n ≤ 14600, the lists of
  bsd/MonskyCheck73, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero73F   s₂(n) = 0 for every n in zeroList
    sel_pos73F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck73F
open MonskyCheck MonskyFast

def zeroList : List Nat := [14402, 14410, 14411, 14419, 14426, 14435, 14443, 14451, 14457, 14458, 14465, 14466, 14467, 14474, 14482, 14498, 14505, 14506, 14507, 14514, 14515, 14522, 14530, 14563, 14578, 14586, 14587]
def posList : List (Nat × Nat) := [(14401, 2), (14403, 2), (14405, 1), (14407, 1), (14413, 3), (14414, 1), (14417, 2), (14421, 1), (14422, 1), (14423, 1), (14429, 1), (14430, 1), (14431, 1), (14433, 2), (14434, 2), (14437, 1), (14438, 1), (14439, 1), (14441, 2), (14442, 2), (14446, 3), (14447, 1), (14449, 2), (14453, 1), (14459, 2), (14461, 1), (14462, 3), (14469, 1), (14470, 1), (14471, 1), (14473, 4), (14477, 1), (14478, 1), (14479, 1), (14483, 2), (14485, 1), (14486, 1), (14487, 1), (14489, 2), (14491, 2), (14493, 1), (14494, 1), (14495, 1), (14497, 2), (14501, 1), (14502, 1), (14503, 1), (14509, 1), (14510, 1), (14511, 1), (14513, 2), (14518, 1), (14519, 1), (14521, 2), (14523, 2), (14527, 1), (14529, 2), (14531, 2), (14533, 1), (14537, 2), (14538, 2), (14539, 2), (14541, 1), (14542, 1), (14543, 1), (14545, 2), (14546, 2), (14547, 2), (14549, 1), (14551, 1), (14554, 2), (14555, 2), (14557, 1), (14558, 1), (14559, 1), (14561, 2), (14565, 1), (14566, 1), (14567, 3), (14569, 2), (14570, 2), (14573, 1), (14574, 1), (14577, 2), (14579, 2), (14581, 1), (14582, 1), (14583, 1), (14585, 2), (14590, 1), (14591, 1), (14593, 2), (14594, 2), (14595, 2), (14597, 1), (14599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero73F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos73F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck73F

#print axioms MonskyCheck73F.sel_zero73F
#print axioms MonskyCheck73F.sel_pos73F
