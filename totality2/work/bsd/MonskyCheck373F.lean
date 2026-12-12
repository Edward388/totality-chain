/-
  bsd/MonskyCheck373F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 74401 ≤ n ≤ 74600, the lists of
  bsd/MonskyCheck373, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero373F   s₂(n) = 0 for every n in zeroList
    sel_pos373F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck373F
open MonskyCheck MonskyFast

def zeroList : List Nat := [74411, 74419, 74426, 74427, 74433, 74435, 74442, 74458, 74467, 74481, 74483, 74499, 74505, 74506, 74507, 74514, 74522, 74530, 74531, 74537, 74553, 74554, 74569, 74570, 74571, 74577, 74579, 74585, 74586, 74587, 74594, 74595]
def posList : List (Nat × Nat) := [(74401, 2), (74402, 2), (74405, 1), (74406, 1), (74407, 1), (74409, 2), (74410, 2), (74413, 1), (74414, 1), (74417, 2), (74418, 2), (74422, 1), (74423, 1), (74429, 1), (74434, 2), (74437, 1), (74438, 1), (74441, 2), (74443, 2), (74445, 1), (74446, 1), (74447, 1), (74449, 2), (74451, 2), (74453, 1), (74454, 3), (74455, 1), (74459, 2), (74461, 1), (74462, 1), (74463, 1), (74465, 4), (74469, 1), (74470, 1), (74471, 1), (74473, 2), (74474, 2), (74477, 3), (74478, 1), (74479, 1), (74482, 2), (74485, 1), (74486, 1), (74487, 1), (74489, 2), (74490, 2), (74491, 2), (74494, 1), (74495, 1), (74497, 2), (74501, 1), (74503, 3), (74509, 1), (74510, 1), (74513, 2), (74515, 2), (74517, 1), (74518, 1), (74519, 1), (74521, 2), (74523, 2), (74526, 1), (74527, 1), (74533, 3), (74534, 1), (74535, 3), (74539, 2), (74541, 1), (74542, 1), (74543, 3), (74545, 2), (74546, 2), (74549, 1), (74551, 1), (74555, 2), (74557, 1), (74558, 1), (74559, 1), (74561, 2), (74563, 2), (74566, 1), (74567, 1), (74573, 1), (74581, 3), (74582, 1), (74590, 1), (74591, 1), (74593, 2), (74597, 1), (74598, 3), (74599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero373F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos373F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck373F

#print axioms MonskyCheck373F.sel_zero373F
#print axioms MonskyCheck373F.sel_pos373F
