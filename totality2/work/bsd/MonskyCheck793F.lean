/-
  bsd/MonskyCheck793F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 158401 ≤ n ≤ 158600, the lists of
  bsd/MonskyCheck793, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero793F   s₂(n) = 0 for every n in zeroList
    sel_pos793F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck793F
open MonskyCheck MonskyFast

def zeroList : List Nat := [158403, 158411, 158419, 158426, 158434, 158435, 158441, 158442, 158443, 158451, 158457, 158458, 158459, 158474, 158483, 158491, 158498, 158505, 158506, 158507, 158514, 158521, 158529, 158530, 158539, 158547, 158563, 158570, 158577, 158586, 158594]
def posList : List (Nat × Nat) := [(158401, 2), (158402, 2), (158405, 1), (158406, 1), (158407, 1), (158410, 2), (158413, 3), (158414, 1), (158415, 1), (158421, 1), (158422, 3), (158423, 1), (158429, 1), (158430, 3), (158431, 1), (158433, 2), (158437, 1), (158438, 1), (158439, 1), (158446, 1), (158449, 2), (158453, 3), (158455, 1), (158461, 1), (158462, 1), (158465, 2), (158467, 2), (158469, 1), (158470, 1), (158471, 1), (158473, 2), (158477, 1), (158478, 1), (158482, 2), (158485, 3), (158486, 1), (158487, 1), (158489, 2), (158493, 1), (158494, 3), (158495, 1), (158497, 2), (158501, 1), (158502, 1), (158503, 1), (158509, 1), (158511, 1), (158513, 2), (158518, 1), (158519, 1), (158523, 2), (158527, 1), (158531, 2), (158533, 1), (158534, 1), (158537, 2), (158538, 2), (158541, 1), (158542, 1), (158543, 3), (158545, 2), (158546, 2), (158549, 1), (158551, 1), (158554, 2), (158555, 2), (158557, 1), (158558, 1), (158559, 1), (158561, 2), (158566, 1), (158567, 1), (158569, 2), (158573, 1), (158574, 1), (158578, 2), (158579, 2), (158581, 1), (158582, 1), (158583, 1), (158585, 2), (158587, 2), (158590, 1), (158591, 1), (158593, 2), (158595, 2), (158597, 1), (158599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero793F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos793F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck793F

#print axioms MonskyCheck793F.sel_zero793F
#print axioms MonskyCheck793F.sel_pos793F
