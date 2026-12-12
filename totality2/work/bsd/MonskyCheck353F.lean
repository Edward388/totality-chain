/-
  bsd/MonskyCheck353F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 70401 ≤ n ≤ 70600, the lists of
  bsd/MonskyCheck353, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero353F   s₂(n) = 0 for every n in zeroList
    sel_pos353F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck353F
open MonskyCheck MonskyFast

def zeroList : List Nat := [70401, 70410, 70417, 70435, 70442, 70451, 70458, 70459, 70466, 70483, 70490, 70498, 70499, 70507, 70513, 70531, 70545, 70547, 70554, 70555, 70563, 70570, 70571, 70579, 70585, 70593, 70595]
def posList : List (Nat × Nat) := [(70402, 2), (70403, 2), (70405, 3), (70406, 1), (70409, 2), (70411, 2), (70414, 1), (70415, 1), (70418, 4), (70419, 2), (70421, 3), (70423, 1), (70426, 2), (70427, 2), (70429, 1), (70430, 1), (70431, 1), (70433, 2), (70437, 1), (70438, 3), (70439, 1), (70441, 2), (70445, 1), (70446, 1), (70447, 1), (70449, 2), (70453, 1), (70454, 1), (70455, 1), (70457, 2), (70463, 3), (70465, 2), (70467, 2), (70469, 1), (70471, 1), (70474, 2), (70477, 1), (70478, 1), (70481, 2), (70482, 2), (70485, 1), (70486, 1), (70487, 1), (70489, 2), (70491, 2), (70493, 1), (70494, 1), (70495, 1), (70501, 1), (70502, 1), (70503, 1), (70505, 2), (70509, 1), (70510, 3), (70514, 2), (70517, 1), (70518, 1), (70519, 3), (70521, 2), (70522, 2), (70523, 2), (70526, 1), (70527, 1), (70529, 2), (70530, 2), (70534, 1), (70535, 1), (70537, 2), (70538, 2), (70539, 2), (70541, 1), (70546, 2), (70549, 1), (70553, 2), (70557, 1), (70558, 1), (70559, 1), (70561, 4), (70562, 2), (70565, 1), (70566, 1), (70567, 1), (70573, 1), (70577, 2), (70581, 3), (70582, 1), (70583, 1), (70586, 2), (70589, 1), (70590, 1), (70591, 3), (70594, 2), (70597, 1), (70598, 1), (70599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero353F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos353F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck353F

#print axioms MonskyCheck353F.sel_zero353F
#print axioms MonskyCheck353F.sel_pos353F
