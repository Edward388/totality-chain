/-
  bsd/MonskyCheck323F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 64401 ≤ n ≤ 64600, the lists of
  bsd/MonskyCheck323, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero323F   s₂(n) = 0 for every n in zeroList
    sel_pos323F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck323F
open MonskyCheck MonskyFast

def zeroList : List Nat := [64401, 64402, 64403, 64410, 64411, 64426, 64434, 64451, 64457, 64459, 64473, 64474, 64482, 64483, 64497, 64499, 64506, 64507, 64515, 64522, 64523, 64531, 64537, 64546, 64562, 64563, 64569, 64578, 64579]
def posList : List (Nat × Nat) := [(64405, 1), (64406, 1), (64407, 1), (64409, 2), (64414, 1), (64415, 3), (64417, 2), (64418, 2), (64419, 2), (64421, 1), (64423, 3), (64427, 2), (64429, 1), (64430, 1), (64433, 2), (64437, 3), (64438, 1), (64439, 1), (64441, 2), (64442, 2), (64443, 2), (64445, 3), (64446, 1), (64453, 1), (64454, 1), (64455, 1), (64461, 1), (64462, 1), (64463, 3), (64465, 2), (64466, 2), (64469, 1), (64470, 1), (64471, 1), (64477, 1), (64478, 3), (64479, 1), (64481, 4), (64486, 3), (64487, 1), (64489, 2), (64490, 2), (64491, 2), (64495, 1), (64498, 2), (64501, 1), (64502, 1), (64505, 2), (64509, 1), (64510, 1), (64511, 3), (64513, 2), (64514, 2), (64517, 1), (64518, 3), (64519, 1), (64526, 1), (64527, 1), (64529, 2), (64534, 3), (64535, 1), (64541, 1), (64542, 1), (64543, 1), (64545, 2), (64547, 2), (64549, 1), (64551, 1), (64553, 2), (64554, 2), (64555, 2), (64559, 1), (64561, 2), (64565, 3), (64567, 1), (64570, 2), (64571, 2), (64573, 1), (64574, 1), (64577, 2), (64581, 1), (64583, 1), (64585, 2), (64586, 2), (64587, 2), (64589, 1), (64590, 1), (64591, 1), (64594, 2), (64595, 2), (64597, 3), (64598, 1), (64599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero323F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos323F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck323F

#print axioms MonskyCheck323F.sel_zero323F
#print axioms MonskyCheck323F.sel_pos323F
