/-
  bsd/MonskyCheck343F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 68401 ≤ n ≤ 68600, the lists of
  bsd/MonskyCheck343, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero343F   s₂(n) = 0 for every n in zeroList
    sel_pos343F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck343F
open MonskyCheck MonskyFast

def zeroList : List Nat := [68426, 68433, 68435, 68442, 68443, 68451, 68458, 68466, 68483, 68491, 68497, 68498, 68505, 68506, 68507, 68513, 68514, 68515, 68522, 68523, 68530, 68531, 68539, 68563, 68570, 68577, 68579, 68585, 68587]
def posList : List (Nat × Nat) := [(68401, 4), (68402, 2), (68405, 3), (68406, 1), (68407, 1), (68410, 2), (68411, 2), (68414, 3), (68415, 3), (68417, 2), (68419, 2), (68421, 1), (68422, 1), (68423, 1), (68429, 1), (68430, 3), (68431, 1), (68434, 2), (68437, 1), (68438, 1), (68439, 1), (68441, 4), (68446, 1), (68447, 1), (68449, 2), (68455, 1), (68457, 2), (68459, 2), (68461, 1), (68462, 1), (68465, 2), (68467, 2), (68469, 1), (68470, 1), (68471, 1), (68473, 2), (68474, 2), (68477, 1), (68478, 1), (68482, 4), (68485, 1), (68487, 1), (68489, 2), (68494, 1), (68495, 1), (68501, 1), (68503, 1), (68509, 1), (68510, 1), (68511, 1), (68518, 1), (68519, 1), (68521, 2), (68527, 1), (68529, 2), (68533, 1), (68534, 1), (68537, 2), (68538, 2), (68541, 1), (68542, 1), (68543, 1), (68545, 2), (68546, 2), (68547, 2), (68549, 1), (68554, 2), (68555, 2), (68557, 1), (68558, 1), (68559, 1), (68561, 2), (68565, 1), (68566, 1), (68567, 1), (68569, 2), (68573, 1), (68574, 1), (68578, 2), (68581, 1), (68582, 1), (68583, 1), (68586, 2), (68591, 1), (68593, 2), (68594, 2), (68595, 2), (68597, 1), (68599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero343F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos343F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck343F

#print axioms MonskyCheck343F.sel_zero343F
#print axioms MonskyCheck343F.sel_pos343F
