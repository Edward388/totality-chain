/-
  bsd/MonskyCheck238F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 47401 ≤ n ≤ 47600, the lists of
  bsd/MonskyCheck238, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero238F   s₂(n) = 0 for every n in zeroList
    sel_pos238F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck238F
open MonskyCheck MonskyFast

def zeroList : List Nat := [47401, 47409, 47411, 47419, 47427, 47435, 47442, 47443, 47458, 47459, 47465, 47467, 47482, 47490, 47491, 47505, 47507, 47515, 47531, 47546, 47554, 47562, 47563, 47570, 47577, 47578, 47587, 47593, 47595]
def posList : List (Nat × Nat) := [(47402, 2), (47405, 1), (47406, 1), (47407, 1), (47410, 2), (47413, 3), (47414, 1), (47415, 1), (47417, 2), (47418, 2), (47422, 1), (47423, 1), (47426, 2), (47429, 1), (47431, 1), (47433, 2), (47434, 2), (47437, 1), (47438, 1), (47441, 2), (47445, 1), (47446, 1), (47447, 1), (47449, 2), (47451, 2), (47453, 1), (47454, 1), (47455, 1), (47461, 1), (47462, 1), (47463, 1), (47469, 1), (47470, 1), (47471, 1), (47473, 2), (47474, 2), (47477, 1), (47478, 1), (47479, 1), (47483, 2), (47485, 1), (47486, 1), (47487, 1), (47494, 1), (47495, 1), (47497, 2), (47498, 2), (47499, 2), (47501, 1), (47503, 1), (47506, 2), (47509, 3), (47510, 1), (47513, 2), (47514, 2), (47517, 3), (47518, 1), (47519, 1), (47521, 2), (47522, 2), (47523, 2), (47527, 1), (47533, 1), (47534, 1), (47535, 3), (47537, 2), (47539, 2), (47541, 1), (47542, 3), (47543, 1), (47545, 2), (47549, 3), (47551, 1), (47555, 2), (47557, 1), (47558, 1), (47559, 1), (47561, 2), (47566, 1), (47567, 1), (47569, 2), (47571, 2), (47573, 3), (47581, 1), (47582, 1), (47585, 2), (47586, 2), (47589, 1), (47590, 1), (47591, 1), (47594, 2), (47597, 1), (47598, 1), (47599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero238F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos238F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck238F

#print axioms MonskyCheck238F.sel_zero238F
#print axioms MonskyCheck238F.sel_pos238F
