/-
  bsd/MonskyCheck113F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 22401 ≤ n ≤ 22600, the lists of
  bsd/MonskyCheck113, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero113F   s₂(n) = 0 for every n in zeroList
    sel_pos113F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck113F
open MonskyCheck MonskyFast

def zeroList : List Nat := [22403, 22411, 22418, 22426, 22427, 22434, 22443, 22449, 22458, 22459, 22483, 22489, 22497, 22499, 22505, 22507, 22521, 22522, 22530, 22531, 22539, 22553, 22555, 22561, 22562, 22569, 22571, 22577, 22578, 22579, 22587, 22593]
def posList : List (Nat × Nat) := [(22402, 2), (22405, 3), (22406, 3), (22407, 1), (22409, 2), (22413, 1), (22414, 1), (22415, 1), (22417, 2), (22421, 1), (22422, 1), (22423, 1), (22429, 1), (22430, 1), (22431, 1), (22433, 2), (22435, 2), (22438, 1), (22439, 1), (22441, 2), (22447, 1), (22451, 2), (22453, 1), (22454, 1), (22457, 2), (22461, 1), (22462, 1), (22463, 1), (22465, 2), (22466, 2), (22467, 2), (22469, 1), (22470, 1), (22471, 1), (22474, 2), (22478, 1), (22479, 1), (22481, 2), (22485, 1), (22486, 1), (22487, 1), (22490, 2), (22493, 1), (22494, 1), (22495, 1), (22498, 2), (22501, 1), (22502, 1), (22503, 1), (22510, 1), (22511, 1), (22513, 2), (22514, 2), (22515, 2), (22517, 1), (22519, 3), (22523, 2), (22526, 1), (22529, 2), (22533, 1), (22534, 3), (22535, 1), (22537, 2), (22538, 2), (22541, 1), (22543, 1), (22546, 2), (22547, 2), (22549, 1), (22551, 1), (22557, 1), (22558, 1), (22559, 3), (22565, 1), (22566, 1), (22567, 1), (22570, 2), (22573, 1), (22574, 1), (22582, 1), (22583, 1), (22585, 2), (22586, 2), (22591, 1), (22594, 2), (22595, 2), (22597, 1), (22598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero113F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos113F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck113F

#print axioms MonskyCheck113F.sel_zero113F
#print axioms MonskyCheck113F.sel_pos113F
