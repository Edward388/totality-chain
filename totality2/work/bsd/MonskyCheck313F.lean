/-
  bsd/MonskyCheck313F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 62401 ≤ n ≤ 62600, the lists of
  bsd/MonskyCheck313, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero313F   s₂(n) = 0 for every n in zeroList
    sel_pos313F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck313F
open MonskyCheck MonskyFast

def zeroList : List Nat := [62411, 62419, 62434, 62435, 62443, 62458, 62459, 62466, 62467, 62474, 62483, 62490, 62499, 62506, 62507, 62513, 62515, 62538, 62539, 62545, 62546, 62547, 62554, 62562, 62563, 62570, 62578, 62579]
def posList : List (Nat × Nat) := [(62401, 2), (62402, 4), (62403, 2), (62405, 1), (62407, 3), (62409, 2), (62413, 3), (62414, 1), (62417, 2), (62418, 2), (62421, 1), (62423, 1), (62427, 2), (62429, 1), (62430, 1), (62431, 1), (62437, 3), (62438, 1), (62439, 1), (62441, 4), (62445, 1), (62446, 1), (62447, 1), (62449, 2), (62454, 1), (62455, 1), (62457, 2), (62461, 1), (62462, 1), (62463, 1), (62470, 1), (62471, 1), (62473, 2), (62477, 1), (62479, 1), (62481, 2), (62482, 2), (62485, 1), (62486, 1), (62489, 2), (62491, 2), (62493, 1), (62494, 1), (62495, 3), (62497, 2), (62498, 2), (62501, 1), (62502, 1), (62503, 3), (62509, 1), (62510, 1), (62511, 1), (62517, 1), (62518, 1), (62519, 1), (62521, 2), (62522, 2), (62526, 1), (62527, 3), (62529, 2), (62531, 2), (62533, 1), (62534, 1), (62535, 1), (62537, 2), (62542, 1), (62543, 1), (62549, 1), (62551, 3), (62553, 2), (62555, 2), (62558, 1), (62561, 4), (62565, 1), (62566, 1), (62567, 1), (62569, 2), (62571, 2), (62574, 1), (62581, 1), (62582, 1), (62583, 1), (62585, 2), (62587, 2), (62589, 1), (62590, 1), (62591, 1), (62593, 2), (62594, 2), (62597, 1), (62598, 1), (62599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero313F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos313F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck313F

#print axioms MonskyCheck313F.sel_zero313F
#print axioms MonskyCheck313F.sel_pos313F
