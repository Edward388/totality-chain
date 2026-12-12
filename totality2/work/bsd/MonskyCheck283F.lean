/-
  bsd/MonskyCheck283F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 56401 ≤ n ≤ 56600, the lists of
  bsd/MonskyCheck283, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero283F   s₂(n) = 0 for every n in zeroList
    sel_pos283F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck283F
open MonskyCheck MonskyFast

def zeroList : List Nat := [56409, 56418, 56434, 56435, 56441, 56443, 56449, 56458, 56465, 56467, 56483, 56490, 56505, 56506, 56514, 56515, 56522, 56523, 56530, 56531, 56545, 56553, 56554, 56561, 56563, 56570, 56577, 56579]
def posList : List (Nat × Nat) := [(56401, 2), (56402, 2), (56405, 3), (56406, 3), (56407, 1), (56410, 2), (56411, 2), (56413, 1), (56414, 1), (56415, 1), (56417, 2), (56419, 2), (56422, 1), (56423, 3), (56426, 2), (56427, 2), (56429, 1), (56431, 1), (56433, 2), (56437, 1), (56438, 1), (56442, 4), (56445, 1), (56447, 1), (56451, 2), (56453, 1), (56455, 1), (56459, 2), (56461, 1), (56462, 1), (56463, 1), (56469, 3), (56470, 1), (56471, 1), (56473, 2), (56474, 2), (56477, 1), (56478, 1), (56479, 1), (56481, 2), (56482, 2), (56485, 1), (56486, 1), (56487, 1), (56489, 2), (56491, 2), (56494, 3), (56495, 1), (56498, 2), (56499, 2), (56501, 1), (56503, 1), (56509, 1), (56510, 1), (56513, 2), (56517, 1), (56518, 1), (56519, 1), (56521, 2), (56526, 1), (56527, 1), (56533, 1), (56534, 1), (56535, 3), (56537, 2), (56539, 2), (56541, 1), (56542, 1), (56543, 1), (56549, 3), (56551, 3), (56555, 2), (56557, 1), (56558, 1), (56559, 1), (56562, 2), (56566, 1), (56567, 1), (56569, 2), (56571, 2), (56573, 1), (56578, 2), (56581, 3), (56582, 3), (56585, 2), (56586, 2), (56587, 2), (56589, 1), (56590, 1), (56591, 1), (56593, 2), (56594, 2), (56597, 1), (56598, 3), (56599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero283F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos283F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck283F

#print axioms MonskyCheck283F.sel_zero283F
#print axioms MonskyCheck283F.sel_pos283F
