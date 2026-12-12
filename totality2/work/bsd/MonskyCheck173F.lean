/-
  bsd/MonskyCheck173F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 34401 ≤ n ≤ 34600, the lists of
  bsd/MonskyCheck173, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero173F   s₂(n) = 0 for every n in zeroList
    sel_pos173F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck173F
open MonskyCheck MonskyFast

def zeroList : List Nat := [34401, 34403, 34409, 34410, 34411, 34419, 34427, 34435, 34442, 34449, 34458, 34466, 34467, 34473, 34474, 34482, 34483, 34489, 34499, 34505, 34507, 34521, 34522, 34531, 34538, 34554, 34561, 34562, 34563, 34570, 34571, 34586, 34595]
def posList : List (Nat × Nat) := [(34402, 2), (34405, 1), (34406, 1), (34413, 1), (34414, 1), (34415, 1), (34417, 2), (34418, 2), (34421, 1), (34422, 3), (34423, 1), (34426, 2), (34429, 1), (34430, 1), (34431, 1), (34433, 2), (34437, 1), (34438, 3), (34439, 1), (34441, 2), (34446, 1), (34451, 2), (34453, 1), (34454, 1), (34455, 1), (34457, 2), (34459, 2), (34462, 1), (34463, 1), (34465, 2), (34469, 1), (34471, 1), (34477, 1), (34478, 1), (34486, 3), (34487, 1), (34490, 2), (34491, 2), (34493, 1), (34494, 1), (34495, 1), (34498, 2), (34501, 1), (34502, 1), (34503, 1), (34509, 1), (34510, 1), (34511, 1), (34513, 2), (34514, 2), (34517, 1), (34518, 3), (34519, 1), (34523, 2), (34526, 1), (34527, 1), (34529, 2), (34530, 2), (34534, 1), (34535, 1), (34537, 2), (34539, 2), (34541, 1), (34543, 1), (34546, 2), (34547, 2), (34549, 1), (34553, 2), (34555, 2), (34557, 1), (34558, 1), (34559, 3), (34565, 1), (34566, 1), (34567, 1), (34573, 3), (34574, 1), (34577, 2), (34579, 2), (34581, 1), (34582, 1), (34583, 1), (34585, 2), (34589, 1), (34590, 1), (34591, 1), (34593, 2), (34597, 3), (34598, 1), (34599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero173F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos173F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck173F

#print axioms MonskyCheck173F.sel_zero173F
#print axioms MonskyCheck173F.sel_pos173F
