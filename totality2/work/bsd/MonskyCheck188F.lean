/-
  bsd/MonskyCheck188F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 37401 ≤ n ≤ 37600, the lists of
  bsd/MonskyCheck188, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero188F   s₂(n) = 0 for every n in zeroList
    sel_pos188F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck188F
open MonskyCheck MonskyFast

def zeroList : List Nat := [37402, 37410, 37418, 37419, 37427, 37433, 37434, 37435, 37451, 37459, 37465, 37473, 37482, 37483, 37490, 37491, 37498, 37506, 37507, 37514, 37545, 37546, 37547, 37555, 37563, 37571, 37579, 37594, 37595]
def posList : List (Nat × Nat) := [(37401, 2), (37403, 2), (37405, 3), (37406, 1), (37407, 3), (37409, 2), (37411, 2), (37414, 1), (37415, 1), (37417, 2), (37421, 1), (37423, 1), (37426, 2), (37429, 1), (37430, 1), (37437, 1), (37438, 1), (37439, 1), (37441, 2), (37442, 4), (37443, 2), (37445, 3), (37447, 1), (37453, 1), (37454, 1), (37455, 1), (37457, 2), (37461, 1), (37462, 1), (37463, 1), (37466, 2), (37469, 1), (37470, 3), (37471, 1), (37474, 2), (37477, 1), (37478, 1), (37481, 2), (37486, 1), (37487, 1), (37489, 2), (37493, 1), (37495, 1), (37497, 2), (37499, 2), (37501, 1), (37502, 3), (37505, 2), (37509, 1), (37511, 1), (37513, 4), (37515, 2), (37517, 1), (37519, 1), (37522, 4), (37523, 2), (37526, 1), (37527, 1), (37529, 2), (37531, 2), (37533, 1), (37535, 1), (37537, 2), (37541, 1), (37542, 1), (37543, 1), (37549, 1), (37551, 1), (37554, 2), (37558, 1), (37561, 2), (37562, 2), (37565, 1), (37567, 1), (37569, 2), (37573, 1), (37574, 1), (37577, 2), (37578, 2), (37581, 1), (37582, 1), (37585, 2), (37586, 2), (37587, 2), (37589, 1), (37590, 1), (37591, 1), (37597, 1), (37598, 1), (37599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero188F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos188F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck188F

#print axioms MonskyCheck188F.sel_zero188F
#print axioms MonskyCheck188F.sel_pos188F
