/-
  bsd/MonskyCheck3.lean — T39 cycle 143: Monsky's 2-Selmer matrix for squarefree 401 ≤ n ≤ 600, by rfl.
  s₂(n) = 0 for 34 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 89 values
  as listed. Agreement with the computed ranks: BSD_LOG cycle 136.
-/
import bsd.MonskyCheck

namespace MonskyCheck3
open MonskyCheck

def zeroList : List Nat := [402, 403, 411, 417, 418, 419, 427, 435, 443, 451, 458, 467, 473, 474, 483, 489, 491, 498, 499, 506, 515, 523, 530, 537, 538, 547, 554, 555, 563, 570, 571, 586, 587, 595]
def posList : List (Nat × Nat) := [(401, 2), (406, 1), (407, 1), (409, 2), (410, 2), (413, 1), (415, 1), (421, 1), (422, 1), (426, 2), (429, 1), (430, 1), (431, 1), (433, 2), (434, 2), (437, 1), (438, 3), (439, 1), (442, 2), (445, 3), (446, 1), (447, 1), (449, 2), (453, 1), (454, 1), (455, 1), (457, 2), (461, 1), (462, 1), (463, 1), (465, 2), (466, 2), (469, 1), (470, 1), (471, 1), (478, 1), (479, 1), (481, 2), (482, 2), (485, 1), (487, 1), (493, 1), (494, 1), (497, 2), (501, 1), (502, 1), (503, 1), (505, 2), (509, 1), (510, 1), (511, 1), (514, 2), (517, 1), (518, 1), (519, 1), (521, 2), (526, 1), (527, 1), (533, 1), (534, 1), (535, 1), (541, 1), (542, 1), (543, 1), (545, 2), (546, 2), (551, 1), (553, 2), (557, 1), (559, 1), (561, 2), (562, 2), (565, 1), (566, 1), (569, 2), (573, 1), (574, 1), (577, 2), (579, 2), (581, 1), (582, 3), (583, 1), (589, 1), (590, 1), (591, 1), (593, 2), (597, 1), (598, 1), (599, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero3 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos3 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck3

#print axioms MonskyCheck3.sel_zero3
#print axioms MonskyCheck3.sel_pos3
