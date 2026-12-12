/-
  bsd/MonskyCheck448F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 89401 ≤ n ≤ 89600, the lists of
  bsd/MonskyCheck448, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero448F   s₂(n) = 0 for every n in zeroList
    sel_pos448F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck448F
open MonskyCheck MonskyFast

def zeroList : List Nat := [89402, 89409, 89410, 89418, 89426, 89443, 89457, 89459, 89467, 89473, 89481, 89482, 89491, 89498, 89507, 89515, 89529, 89531, 89538, 89539, 89546, 89547, 89553, 89562, 89563, 89569, 89578, 89585, 89594]
def posList : List (Nat × Nat) := [(89403, 2), (89405, 3), (89407, 1), (89411, 2), (89413, 1), (89414, 1), (89417, 2), (89421, 1), (89422, 1), (89423, 3), (89427, 2), (89429, 3), (89430, 1), (89431, 1), (89434, 2), (89435, 2), (89437, 3), (89438, 1), (89439, 1), (89441, 2), (89445, 1), (89446, 1), (89447, 3), (89449, 2), (89453, 1), (89454, 1), (89455, 1), (89458, 2), (89461, 3), (89462, 3), (89463, 1), (89465, 2), (89466, 2), (89470, 1), (89471, 1), (89477, 1), (89479, 1), (89483, 2), (89485, 1), (89486, 1), (89489, 2), (89490, 2), (89493, 3), (89494, 1), (89495, 1), (89497, 2), (89499, 2), (89501, 1), (89502, 1), (89503, 3), (89506, 2), (89509, 1), (89510, 1), (89511, 1), (89513, 2), (89517, 1), (89518, 3), (89519, 1), (89521, 2), (89522, 4), (89526, 1), (89527, 1), (89530, 2), (89533, 1), (89534, 1), (89535, 1), (89537, 2), (89542, 1), (89543, 1), (89545, 2), (89549, 3), (89551, 1), (89554, 2), (89555, 2), (89558, 1), (89561, 2), (89565, 1), (89566, 1), (89567, 1), (89571, 2), (89573, 1), (89574, 3), (89579, 2), (89581, 1), (89582, 1), (89583, 1), (89587, 2), (89589, 1), (89591, 1), (89593, 2), (89597, 1), (89598, 1), (89599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero448F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos448F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck448F

#print axioms MonskyCheck448F.sel_zero448F
#print axioms MonskyCheck448F.sel_pos448F
