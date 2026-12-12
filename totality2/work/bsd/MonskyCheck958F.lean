/-
  bsd/MonskyCheck958F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 191401 ≤ n ≤ 191600, the lists of
  bsd/MonskyCheck958, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero958F   s₂(n) = 0 for every n in zeroList
    sel_pos958F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck958F
open MonskyCheck MonskyFast

def zeroList : List Nat := [191402, 191409, 191410, 191411, 191419, 191427, 191433, 191434, 191435, 191442, 191458, 191459, 191467, 191481, 191482, 191490, 191491, 191505, 191507, 191514, 191515, 191521, 191522, 191531, 191546, 191553, 191554, 191555, 191563, 191570, 191571, 191578, 191579, 191594]
def posList : List (Nat × Nat) := [(191401, 2), (191405, 3), (191406, 3), (191407, 1), (191413, 1), (191414, 1), (191415, 1), (191417, 2), (191418, 2), (191423, 1), (191426, 2), (191429, 1), (191431, 1), (191437, 1), (191438, 1), (191441, 2), (191445, 1), (191446, 1), (191447, 1), (191449, 2), (191451, 2), (191453, 1), (191454, 1), (191461, 1), (191462, 1), (191463, 1), (191465, 2), (191469, 1), (191470, 3), (191471, 1), (191473, 2), (191474, 2), (191478, 1), (191479, 1), (191483, 2), (191485, 1), (191486, 1), (191487, 1), (191489, 2), (191494, 1), (191495, 1), (191497, 2), (191499, 2), (191501, 1), (191503, 1), (191506, 2), (191509, 1), (191510, 1), (191513, 2), (191517, 1), (191518, 3), (191519, 1), (191523, 2), (191526, 1), (191527, 1), (191530, 2), (191533, 1), (191534, 1), (191537, 2), (191539, 4), (191542, 1), (191545, 4), (191549, 1), (191551, 1), (191557, 1), (191559, 1), (191561, 2), (191562, 2), (191566, 1), (191567, 3), (191569, 2), (191573, 3), (191577, 2), (191581, 1), (191582, 1), (191585, 2), (191586, 2), (191587, 2), (191589, 1), (191591, 1), (191593, 4), (191595, 2), (191597, 1), (191598, 1), (191599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero958F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos958F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck958F

#print axioms MonskyCheck958F.sel_zero958F
#print axioms MonskyCheck958F.sel_pos958F
