/-
  bsd/MonskyCheck128F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 25401 ≤ n ≤ 25600, the lists of
  bsd/MonskyCheck128, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero128F   s₂(n) = 0 for every n in zeroList
    sel_pos128F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck128F
open MonskyCheck MonskyFast

def zeroList : List Nat := [25401, 25402, 25411, 25435, 25451, 25458, 25465, 25466, 25481, 25482, 25483, 25490, 25491, 25499, 25507, 25514, 25521, 25523, 25539, 25545, 25554, 25562, 25570, 25571, 25579, 25585, 25586]
def posList : List (Nat × Nat) := [(25403, 2), (25405, 3), (25406, 1), (25409, 2), (25413, 1), (25414, 1), (25415, 1), (25417, 2), (25418, 2), (25419, 2), (25421, 1), (25422, 1), (25423, 1), (25426, 2), (25427, 2), (25429, 1), (25430, 1), (25433, 2), (25437, 1), (25438, 3), (25439, 1), (25441, 2), (25442, 2), (25445, 1), (25446, 1), (25447, 1), (25449, 2), (25453, 1), (25454, 1), (25455, 1), (25457, 2), (25459, 2), (25462, 1), (25463, 1), (25467, 2), (25469, 1), (25471, 1), (25473, 2), (25474, 2), (25477, 3), (25478, 1), (25485, 1), (25486, 1), (25487, 1), (25489, 2), (25493, 3), (25494, 1), (25495, 1), (25498, 2), (25501, 1), (25502, 1), (25503, 1), (25505, 2), (25509, 1), (25510, 1), (25511, 1), (25513, 2), (25517, 1), (25518, 1), (25522, 2), (25526, 1), (25527, 1), (25530, 2), (25534, 1), (25535, 1), (25537, 2), (25541, 1), (25543, 1), (25546, 2), (25547, 2), (25549, 1), (25553, 2), (25555, 2), (25557, 1), (25558, 1), (25559, 1), (25561, 2), (25563, 2), (25565, 1), (25566, 1), (25567, 1), (25573, 1), (25574, 1), (25577, 2), (25581, 1), (25582, 1), (25583, 1), (25589, 1), (25590, 1), (25591, 1), (25593, 2), (25594, 2), (25595, 2), (25597, 1), (25598, 1), (25599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero128F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos128F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck128F

#print axioms MonskyCheck128F.sel_zero128F
#print axioms MonskyCheck128F.sel_pos128F
