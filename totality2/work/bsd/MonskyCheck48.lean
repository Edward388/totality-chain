/-
  bsd/MonskyCheck48.lean — T39 cycle 384 (goal G105): Monsky's 2-Selmer matrix for squarefree 9401 ≤ n ≤ 9600, by rfl.
  s₂(n) = 0 for 30 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 90 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck48
open MonskyCheck

def zeroList : List Nat := [9402, 9403, 9410, 9411, 9417, 9418, 9419, 9426, 9427, 9443, 9449, 9466, 9467, 9474, 9481, 9489, 9491, 9499, 9514, 9515, 9530, 9538, 9539, 9545, 9547, 9561, 9563, 9570, 9578, 9587]
def posList : List (Nat × Nat) := [(9401, 2), (9406, 1), (9407, 3), (9413, 1), (9415, 1), (9421, 1), (9422, 3), (9429, 1), (9430, 3), (9431, 1), (9433, 2), (9434, 2), (9435, 2), (9437, 1), (9439, 1), (9442, 2), (9445, 3), (9446, 1), (9447, 1), (9451, 2), (9453, 1), (9454, 1), (9455, 1), (9458, 2), (9461, 1), (9462, 3), (9463, 1), (9465, 2), (9469, 3), (9470, 1), (9471, 1), (9473, 2), (9478, 1), (9479, 1), (9482, 2), (9483, 2), (9485, 1), (9487, 1), (9490, 2), (9493, 1), (9494, 1), (9497, 2), (9498, 2), (9501, 1), (9502, 1), (9503, 3), (9505, 2), (9507, 2), (9509, 1), (9510, 1), (9511, 1), (9517, 1), (9518, 1), (9519, 1), (9521, 2), (9523, 2), (9526, 3), (9527, 1), (9529, 2), (9533, 1), (9534, 1), (9535, 1), (9541, 1), (9542, 1), (9543, 1), (9546, 2), (9551, 1), (9553, 2), (9554, 4), (9557, 1), (9562, 2), (9565, 1), (9566, 1), (9569, 2), (9571, 2), (9573, 1), (9574, 1), (9577, 2), (9579, 2), (9581, 1), (9582, 1), (9586, 2), (9589, 1), (9590, 1), (9591, 1), (9593, 2), (9595, 2), (9597, 3), (9598, 1), (9599, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero48 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos48 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck48

#print axioms MonskyCheck48.sel_zero48
#print axioms MonskyCheck48.sel_pos48
