/-
  bsd/MonskyCheck198F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 39401 ≤ n ≤ 39600, the lists of
  bsd/MonskyCheck198, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero198F   s₂(n) = 0 for every n in zeroList
    sel_pos198F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck198F
open MonskyCheck MonskyFast

def zeroList : List Nat := [39403, 39418, 39419, 39426, 39434, 39441, 39442, 39443, 39451, 39458, 39466, 39467, 39489, 39499, 39513, 39523, 39530, 39538, 39539, 39561, 39562, 39563, 39577, 39579, 39585, 39587]
def posList : List (Nat × Nat) := [(39405, 1), (39406, 1), (39407, 1), (39409, 2), (39410, 2), (39413, 1), (39414, 1), (39415, 1), (39417, 2), (39421, 1), (39422, 3), (39423, 1), (39427, 2), (39430, 1), (39431, 1), (39433, 2), (39435, 2), (39437, 1), (39439, 1), (39449, 2), (39453, 1), (39454, 1), (39455, 1), (39457, 2), (39459, 2), (39461, 1), (39462, 3), (39463, 1), (39469, 1), (39470, 1), (39471, 1), (39473, 2), (39477, 1), (39478, 1), (39479, 1), (39481, 2), (39482, 2), (39485, 3), (39486, 1), (39487, 1), (39490, 2), (39491, 2), (39493, 1), (39495, 1), (39497, 2), (39498, 2), (39502, 1), (39503, 1), (39505, 2), (39506, 2), (39507, 2), (39509, 1), (39511, 1), (39514, 2), (39515, 2), (39517, 1), (39518, 1), (39521, 2), (39522, 2), (39526, 1), (39529, 2), (39531, 2), (39533, 3), (39534, 1), (39535, 1), (39541, 1), (39542, 1), (39545, 2), (39547, 2), (39549, 1), (39551, 1), (39553, 2), (39554, 2), (39557, 1), (39558, 3), (39559, 3), (39565, 1), (39566, 1), (39569, 2), (39570, 2), (39571, 2), (39574, 1), (39578, 2), (39581, 1), (39583, 1), (39586, 2), (39589, 1), (39590, 1), (39594, 2), (39595, 2), (39597, 1), (39598, 1), (39599, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero198F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos198F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck198F

#print axioms MonskyCheck198F.sel_zero198F
#print axioms MonskyCheck198F.sel_pos198F
