/-
  bsd/MonskyCheck163F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 32401 ≤ n ≤ 32600, the lists of
  bsd/MonskyCheck163, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero163F   s₂(n) = 0 for every n in zeroList
    sel_pos163F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck163F
open MonskyCheck MonskyFast

def zeroList : List Nat := [32411, 32419, 32426, 32435, 32442, 32443, 32458, 32459, 32467, 32482, 32491, 32506, 32507, 32514, 32515, 32522, 32530, 32531, 32538, 32539, 32545, 32547, 32554, 32555, 32563, 32570, 32577, 32578, 32579, 32586, 32587, 32593, 32594]
def posList : List (Nat × Nat) := [(32401, 2), (32402, 4), (32403, 2), (32405, 3), (32406, 1), (32407, 3), (32410, 2), (32413, 1), (32414, 1), (32415, 3), (32417, 2), (32421, 1), (32422, 1), (32423, 1), (32429, 1), (32430, 1), (32431, 3), (32433, 2), (32434, 2), (32437, 1), (32439, 1), (32441, 2), (32446, 1), (32447, 1), (32449, 2), (32451, 2), (32453, 1), (32455, 1), (32457, 2), (32461, 1), (32462, 1), (32465, 2), (32466, 2), (32469, 1), (32470, 1), (32471, 1), (32473, 2), (32474, 2), (32477, 1), (32478, 1), (32479, 1), (32483, 2), (32485, 3), (32486, 1), (32489, 2), (32493, 1), (32494, 1), (32495, 1), (32497, 2), (32498, 2), (32501, 1), (32502, 1), (32503, 1), (32505, 2), (32509, 1), (32510, 1), (32511, 1), (32513, 2), (32518, 1), (32519, 1), (32521, 4), (32523, 2), (32527, 1), (32529, 2), (32533, 1), (32534, 1), (32537, 2), (32541, 1), (32542, 1), (32543, 3), (32546, 2), (32551, 1), (32557, 1), (32558, 3), (32559, 1), (32561, 2), (32565, 1), (32566, 1), (32567, 1), (32569, 2), (32573, 1), (32574, 1), (32581, 1), (32582, 1), (32583, 1), (32590, 1), (32591, 1), (32595, 2), (32597, 3), (32599, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero163F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos163F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck163F

#print axioms MonskyCheck163F.sel_zero163F
#print axioms MonskyCheck163F.sel_pos163F
