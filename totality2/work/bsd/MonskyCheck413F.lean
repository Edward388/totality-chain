/-
  bsd/MonskyCheck413F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 82401 ≤ n ≤ 82600, the lists of
  bsd/MonskyCheck413, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero413F   s₂(n) = 0 for every n in zeroList
    sel_pos413F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck413F
open MonskyCheck MonskyFast

def zeroList : List Nat := [82411, 82426, 82434, 82435, 82441, 82442, 82483, 82489, 82490, 82491, 82498, 82499, 82507, 82515, 82531, 82537, 82538, 82545, 82546, 82547, 82554, 82563, 82569, 82571, 82577, 82578, 82586, 82594]
def posList : List (Nat × Nat) := [(82402, 2), (82403, 2), (82405, 3), (82406, 1), (82407, 1), (82409, 2), (82410, 2), (82414, 3), (82415, 3), (82417, 2), (82419, 2), (82421, 1), (82423, 1), (82427, 2), (82429, 1), (82430, 1), (82433, 4), (82437, 1), (82438, 1), (82439, 1), (82443, 2), (82445, 1), (82446, 1), (82447, 1), (82451, 2), (82453, 1), (82454, 1), (82455, 1), (82457, 2), (82459, 2), (82461, 1), (82462, 1), (82463, 1), (82465, 2), (82466, 2), (82469, 1), (82470, 1), (82471, 1), (82473, 2), (82474, 2), (82477, 1), (82478, 1), (82479, 1), (82481, 2), (82482, 2), (82486, 1), (82487, 1), (82493, 1), (82495, 1), (82497, 2), (82501, 1), (82502, 1), (82505, 2), (82506, 2), (82509, 1), (82510, 1), (82511, 1), (82513, 2), (82514, 2), (82517, 1), (82518, 1), (82519, 1), (82523, 2), (82526, 1), (82527, 1), (82529, 2), (82533, 1), (82534, 1), (82535, 1), (82541, 1), (82542, 1), (82543, 1), (82549, 1), (82551, 1), (82553, 2), (82555, 2), (82558, 1), (82559, 1), (82561, 2), (82562, 2), (82567, 1), (82570, 2), (82573, 1), (82574, 1), (82579, 2), (82581, 1), (82582, 1), (82583, 1), (82585, 2), (82587, 2), (82589, 3), (82590, 1), (82591, 1), (82595, 2), (82597, 1), (82598, 1), (82599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero413F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos413F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck413F

#print axioms MonskyCheck413F.sel_zero413F
#print axioms MonskyCheck413F.sel_pos413F
