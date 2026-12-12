/-
  bsd/MonskyCheck928F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 185401 ≤ n ≤ 185600, the lists of
  bsd/MonskyCheck928, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero928F   s₂(n) = 0 for every n in zeroList
    sel_pos928F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck928F
open MonskyCheck MonskyFast

def zeroList : List Nat := [185410, 185411, 185419, 185433, 185434, 185435, 185442, 185443, 185449, 185451, 185457, 185458, 185459, 185467, 185482, 185483, 185489, 185491, 185507, 185515, 185529, 185530, 185531, 185537, 185539, 185545, 185555, 185570, 185577, 185578, 185586, 185587, 185595]
def posList : List (Nat × Nat) := [(185401, 2), (185402, 2), (185403, 2), (185405, 1), (185406, 1), (185407, 1), (185413, 1), (185414, 1), (185415, 1), (185417, 2), (185421, 1), (185422, 1), (185423, 3), (185426, 2), (185429, 1), (185430, 1), (185431, 1), (185437, 3), (185438, 1), (185439, 1), (185441, 2), (185446, 1), (185447, 1), (185453, 1), (185455, 1), (185461, 1), (185462, 1), (185466, 2), (185469, 1), (185470, 1), (185471, 1), (185474, 2), (185477, 1), (185478, 1), (185479, 3), (185485, 1), (185486, 1), (185487, 1), (185494, 1), (185495, 1), (185497, 2), (185498, 2), (185501, 3), (185502, 1), (185503, 3), (185505, 2), (185506, 2), (185509, 1), (185510, 1), (185511, 1), (185513, 2), (185518, 1), (185519, 1), (185521, 2), (185522, 2), (185523, 2), (185527, 1), (185533, 1), (185534, 1), (185541, 1), (185542, 3), (185543, 1), (185546, 2), (185547, 2), (185549, 1), (185551, 1), (185557, 1), (185558, 1), (185559, 1), (185561, 4), (185565, 1), (185566, 3), (185567, 1), (185569, 2), (185573, 1), (185574, 1), (185579, 2), (185581, 1), (185582, 1), (185583, 1), (185585, 2), (185590, 1), (185591, 3), (185593, 2), (185594, 2), (185597, 1), (185599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero928F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos928F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck928F

#print axioms MonskyCheck928F.sel_zero928F
#print axioms MonskyCheck928F.sel_pos928F
