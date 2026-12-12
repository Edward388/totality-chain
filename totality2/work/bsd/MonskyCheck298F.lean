/-
  bsd/MonskyCheck298F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 59401 ≤ n ≤ 59600, the lists of
  bsd/MonskyCheck298, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero298F   s₂(n) = 0 for every n in zeroList
    sel_pos298F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck298F
open MonskyCheck MonskyFast

def zeroList : List Nat := [59419, 59426, 59433, 59434, 59435, 59442, 59443, 59457, 59465, 59466, 59467, 59474, 59482, 59483, 59505, 59507, 59514, 59515, 59521, 59523, 59529, 59530, 59531, 59538, 59539, 59546, 59554, 59555, 59570, 59578, 59579, 59586, 59594]
def posList : List (Nat × Nat) := [(59401, 2), (59402, 2), (59403, 2), (59406, 1), (59407, 1), (59410, 2), (59413, 1), (59414, 1), (59415, 3), (59417, 2), (59421, 1), (59422, 1), (59423, 1), (59429, 1), (59430, 1), (59431, 1), (59438, 1), (59439, 1), (59441, 2), (59446, 1), (59447, 1), (59449, 2), (59451, 2), (59453, 1), (59455, 1), (59458, 2), (59459, 2), (59461, 3), (59462, 1), (59469, 1), (59470, 1), (59471, 1), (59473, 2), (59477, 1), (59478, 3), (59479, 1), (59485, 1), (59487, 1), (59489, 2), (59491, 2), (59493, 1), (59494, 1), (59495, 1), (59497, 2), (59498, 2), (59501, 3), (59502, 1), (59503, 1), (59506, 2), (59509, 1), (59510, 1), (59511, 1), (59513, 2), (59518, 1), (59519, 1), (59522, 2), (59527, 1), (59533, 1), (59537, 2), (59541, 1), (59542, 1), (59543, 1), (59545, 2), (59547, 2), (59549, 1), (59551, 1), (59557, 1), (59558, 3), (59559, 1), (59561, 2), (59563, 2), (59566, 1), (59567, 1), (59569, 2), (59573, 3), (59574, 1), (59577, 2), (59581, 1), (59583, 1), (59585, 2), (59587, 2), (59590, 1), (59591, 3), (59593, 2), (59595, 2), (59597, 3), (59599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero298F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos298F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck298F

#print axioms MonskyCheck298F.sel_zero298F
#print axioms MonskyCheck298F.sel_pos298F
