/-
  bsd/MonskyCheck233F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 46401 ≤ n ≤ 46600, the lists of
  bsd/MonskyCheck233, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero233F   s₂(n) = 0 for every n in zeroList
    sel_pos233F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck233F
open MonskyCheck MonskyFast

def zeroList : List Nat := [46401, 46409, 46410, 46411, 46417, 46419, 46426, 46427, 46433, 46435, 46443, 46451, 46474, 46482, 46491, 46497, 46498, 46499, 46507, 46514, 46522, 46523, 46538, 46545, 46554, 46570, 46571, 46579, 46586, 46587]
def posList : List (Nat × Nat) := [(46402, 2), (46405, 3), (46406, 1), (46407, 1), (46414, 1), (46415, 1), (46418, 2), (46421, 1), (46423, 1), (46429, 3), (46430, 1), (46434, 2), (46437, 3), (46438, 3), (46439, 1), (46441, 2), (46442, 2), (46445, 1), (46446, 1), (46447, 1), (46453, 1), (46454, 1), (46455, 1), (46457, 2), (46459, 2), (46461, 1), (46462, 1), (46463, 3), (46465, 2), (46466, 2), (46469, 1), (46470, 1), (46471, 1), (46473, 2), (46477, 1), (46478, 1), (46479, 1), (46481, 2), (46483, 2), (46486, 3), (46487, 1), (46489, 2), (46490, 2), (46493, 1), (46495, 1), (46502, 1), (46505, 2), (46506, 2), (46509, 1), (46510, 1), (46511, 1), (46513, 4), (46515, 2), (46517, 1), (46518, 3), (46519, 1), (46526, 1), (46527, 1), (46531, 2), (46533, 1), (46534, 1), (46535, 1), (46537, 2), (46541, 1), (46542, 1), (46543, 1), (46547, 2), (46549, 1), (46551, 1), (46553, 2), (46555, 2), (46558, 1), (46559, 1), (46561, 2), (46562, 2), (46563, 2), (46565, 1), (46567, 1), (46573, 1), (46574, 1), (46577, 2), (46578, 2), (46581, 1), (46582, 1), (46583, 1), (46589, 1), (46590, 1), (46591, 1), (46594, 2), (46595, 2), (46597, 3), (46598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero233F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos233F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck233F

#print axioms MonskyCheck233F.sel_zero233F
#print axioms MonskyCheck233F.sel_pos233F
