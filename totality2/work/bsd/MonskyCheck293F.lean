/-
  bsd/MonskyCheck293F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 58401 ≤ n ≤ 58600, the lists of
  bsd/MonskyCheck293, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero293F   s₂(n) = 0 for every n in zeroList
    sel_pos293F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck293F
open MonskyCheck MonskyFast

def zeroList : List Nat := [58403, 58411, 58427, 58434, 58435, 58442, 58449, 58451, 58465, 58498, 58513, 58515, 58521, 58523, 58529, 58530, 58531, 58538, 58547, 58553, 58569, 58570, 58571, 58577, 58578, 58579, 58586, 58587, 58593]
def posList : List (Nat × Nat) := [(58402, 2), (58405, 3), (58406, 1), (58407, 1), (58409, 2), (58413, 1), (58414, 1), (58415, 1), (58417, 2), (58418, 2), (58421, 1), (58422, 1), (58423, 1), (58426, 2), (58429, 1), (58430, 1), (58431, 1), (58433, 2), (58438, 1), (58439, 1), (58441, 2), (58445, 3), (58447, 1), (58453, 1), (58454, 1), (58458, 2), (58459, 2), (58461, 1), (58462, 1), (58463, 1), (58466, 4), (58467, 2), (58469, 1), (58470, 1), (58471, 3), (58477, 1), (58478, 1), (58479, 3), (58481, 2), (58483, 2), (58485, 1), (58486, 1), (58487, 1), (58489, 2), (58490, 2), (58493, 3), (58494, 1), (58495, 1), (58497, 2), (58499, 2), (58501, 1), (58502, 1), (58503, 1), (58505, 2), (58507, 2), (58510, 1), (58511, 1), (58514, 4), (58517, 1), (58519, 1), (58522, 2), (58526, 1), (58533, 1), (58534, 1), (58535, 1), (58537, 2), (58539, 2), (58541, 1), (58542, 1), (58543, 1), (58546, 4), (58549, 1), (58551, 3), (58557, 1), (58558, 1), (58559, 1), (58561, 2), (58562, 2), (58565, 1), (58566, 1), (58567, 1), (58573, 1), (58574, 1), (58582, 1), (58583, 3), (58585, 2), (58589, 1), (58591, 1), (58594, 2), (58595, 2), (58597, 1), (58598, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero293F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos293F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck293F

#print axioms MonskyCheck293F.sel_zero293F
#print axioms MonskyCheck293F.sel_pos293F
