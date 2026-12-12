/-
  bsd/MonskyCheck383F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 76401 ≤ n ≤ 76600, the lists of
  bsd/MonskyCheck383, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero383F   s₂(n) = 0 for every n in zeroList
    sel_pos383F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck383F
open MonskyCheck MonskyFast

def zeroList : List Nat := [76403, 76417, 76418, 76426, 76433, 76434, 76435, 76451, 76466, 76474, 76483, 76506, 76507, 76513, 76514, 76521, 76522, 76523, 76530, 76547, 76569, 76578, 76579, 76586]
def posList : List (Nat × Nat) := [(76402, 2), (76405, 1), (76406, 1), (76407, 1), (76409, 2), (76411, 2), (76413, 1), (76414, 1), (76415, 1), (76421, 1), (76422, 1), (76423, 1), (76427, 2), (76429, 1), (76430, 1), (76431, 3), (76438, 1), (76439, 1), (76441, 2), (76442, 2), (76443, 2), (76445, 3), (76447, 1), (76449, 2), (76453, 1), (76454, 1), (76457, 2), (76458, 2), (76459, 2), (76461, 1), (76462, 1), (76463, 1), (76465, 4), (76467, 2), (76469, 1), (76470, 1), (76471, 1), (76477, 1), (76478, 1), (76479, 3), (76481, 2), (76485, 1), (76486, 1), (76487, 1), (76490, 2), (76493, 1), (76494, 1), (76495, 1), (76497, 2), (76498, 2), (76499, 2), (76501, 3), (76502, 1), (76503, 1), (76505, 2), (76510, 1), (76511, 1), (76515, 2), (76517, 1), (76519, 1), (76526, 1), (76529, 2), (76533, 1), (76534, 1), (76535, 1), (76537, 2), (76539, 2), (76541, 1), (76542, 1), (76543, 1), (76546, 2), (76549, 1), (76551, 1), (76553, 2), (76555, 2), (76558, 1), (76559, 1), (76561, 2), (76562, 2), (76565, 1), (76566, 1), (76567, 1), (76570, 2), (76571, 2), (76573, 1), (76574, 1), (76577, 4), (76583, 1), (76589, 1), (76591, 1), (76594, 2), (76595, 2), (76597, 1), (76598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero383F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos383F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck383F

#print axioms MonskyCheck383F.sel_zero383F
#print axioms MonskyCheck383F.sel_pos383F
