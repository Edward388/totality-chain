/-
  bsd/MonskyCheck288F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 57401 ≤ n ≤ 57600, the lists of
  bsd/MonskyCheck288, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero288F   s₂(n) = 0 for every n in zeroList
    sel_pos288F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck288F
open MonskyCheck MonskyFast

def zeroList : List Nat := [57409, 57410, 57417, 57419, 57426, 57427, 57435, 57441, 57443, 57459, 57466, 57467, 57489, 57490, 57497, 57505, 57513, 57514, 57515, 57522, 57530, 57538, 57539, 57547, 57553, 57562, 57563, 57571, 57578, 57579, 57587, 57594]
def posList : List (Nat × Nat) := [(57401, 2), (57403, 2), (57405, 3), (57406, 1), (57407, 1), (57413, 1), (57414, 1), (57415, 1), (57418, 2), (57421, 1), (57422, 1), (57423, 1), (57430, 1), (57431, 1), (57433, 2), (57437, 1), (57439, 1), (57442, 2), (57445, 3), (57446, 1), (57449, 2), (57451, 2), (57453, 1), (57454, 1), (57455, 1), (57457, 2), (57458, 2), (57461, 3), (57462, 1), (57463, 1), (57469, 3), (57470, 1), (57471, 1), (57473, 2), (57478, 1), (57479, 1), (57481, 2), (57482, 2), (57485, 1), (57486, 1), (57487, 1), (57491, 2), (57493, 1), (57494, 3), (57495, 1), (57499, 2), (57502, 1), (57503, 1), (57506, 2), (57507, 2), (57509, 1), (57517, 3), (57518, 1), (57521, 4), (57523, 2), (57527, 1), (57529, 2), (57531, 2), (57533, 1), (57534, 1), (57535, 1), (57541, 1), (57542, 1), (57543, 1), (57545, 2), (57549, 1), (57551, 3), (57554, 2), (57557, 1), (57558, 1), (57559, 1), (57561, 2), (57565, 3), (57566, 1), (57567, 1), (57569, 2), (57570, 2), (57574, 1), (57577, 2), (57581, 1), (57583, 1), (57585, 2), (57586, 2), (57589, 1), (57590, 1), (57593, 2), (57595, 2), (57597, 1), (57598, 1), (57599, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero288F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos288F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck288F

#print axioms MonskyCheck288F.sel_zero288F
#print axioms MonskyCheck288F.sel_pos288F
