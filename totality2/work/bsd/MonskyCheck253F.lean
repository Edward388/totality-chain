/-
  bsd/MonskyCheck253F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 50401 ≤ n ≤ 50600, the lists of
  bsd/MonskyCheck253, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero253F   s₂(n) = 0 for every n in zeroList
    sel_pos253F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck253F
open MonskyCheck MonskyFast

def zeroList : List Nat := [50402, 50403, 50411, 50426, 50433, 50435, 50443, 50451, 50458, 50459, 50474, 50482, 50491, 50505, 50506, 50514, 50515, 50521, 50522, 50529, 50539, 50563, 50570, 50577, 50579, 50586, 50587, 50595]
def posList : List (Nat × Nat) := [(50401, 2), (50405, 1), (50406, 1), (50407, 1), (50413, 1), (50414, 1), (50415, 3), (50417, 2), (50419, 2), (50422, 3), (50423, 1), (50429, 1), (50431, 1), (50434, 2), (50437, 1), (50438, 1), (50439, 1), (50441, 2), (50442, 2), (50446, 1), (50447, 1), (50449, 2), (50453, 1), (50455, 1), (50461, 1), (50462, 3), (50465, 2), (50466, 2), (50467, 2), (50469, 1), (50471, 3), (50473, 2), (50477, 1), (50478, 1), (50479, 1), (50483, 2), (50485, 1), (50486, 1), (50487, 1), (50489, 2), (50493, 1), (50494, 1), (50495, 1), (50497, 2), (50498, 2), (50501, 1), (50502, 3), (50503, 1), (50507, 2), (50509, 3), (50510, 1), (50511, 1), (50513, 2), (50518, 1), (50523, 2), (50527, 1), (50530, 2), (50533, 1), (50534, 3), (50537, 4), (50538, 2), (50541, 1), (50542, 1), (50543, 1), (50545, 2), (50546, 2), (50547, 2), (50549, 1), (50551, 1), (50554, 2), (50555, 2), (50557, 1), (50558, 3), (50559, 1), (50561, 4), (50565, 1), (50566, 3), (50567, 1), (50569, 2), (50573, 1), (50574, 1), (50581, 1), (50582, 1), (50583, 3), (50585, 2), (50590, 1), (50591, 1), (50593, 2), (50594, 4), (50597, 1), (50599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero253F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos253F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck253F

#print axioms MonskyCheck253F.sel_zero253F
#print axioms MonskyCheck253F.sel_pos253F
