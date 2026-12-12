/-
  bsd/MonskyCheck463F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 92401 ≤ n ≤ 92600, the lists of
  bsd/MonskyCheck463, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero463F   s₂(n) = 0 for every n in zeroList
    sel_pos463F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck463F
open MonskyCheck MonskyFast

def zeroList : List Nat := [92409, 92419, 92427, 92435, 92458, 92459, 92467, 92474, 92481, 92482, 92483, 92490, 92491, 92499, 92506, 92507, 92515, 92522, 92530, 92531, 92545, 92553, 92554, 92555, 92562, 92570, 92571, 92577, 92579, 92586, 92587, 92594, 92595]
def posList : List (Nat × Nat) := [(92401, 2), (92402, 2), (92405, 3), (92406, 1), (92407, 1), (92410, 2), (92411, 2), (92413, 1), (92415, 1), (92417, 2), (92418, 2), (92422, 1), (92423, 1), (92426, 2), (92429, 1), (92431, 1), (92433, 2), (92434, 2), (92437, 1), (92438, 1), (92441, 2), (92442, 2), (92445, 1), (92446, 3), (92447, 3), (92449, 2), (92451, 2), (92453, 1), (92454, 1), (92461, 1), (92462, 1), (92465, 2), (92469, 1), (92470, 1), (92471, 1), (92473, 2), (92477, 1), (92478, 1), (92479, 1), (92485, 1), (92486, 3), (92487, 1), (92489, 2), (92494, 1), (92495, 1), (92497, 4), (92498, 2), (92501, 1), (92503, 1), (92505, 2), (92509, 1), (92513, 2), (92514, 2), (92517, 1), (92518, 1), (92519, 3), (92521, 2), (92523, 2), (92526, 1), (92527, 1), (92533, 1), (92534, 1), (92535, 3), (92537, 4), (92539, 2), (92541, 1), (92542, 1), (92543, 1), (92546, 2), (92549, 1), (92551, 1), (92557, 1), (92558, 1), (92559, 1), (92563, 2), (92566, 1), (92567, 1), (92569, 2), (92573, 3), (92578, 2), (92581, 1), (92582, 1), (92585, 2), (92589, 1), (92590, 1), (92591, 1), (92593, 2), (92597, 1), (92598, 1), (92599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero463F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos463F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck463F

#print axioms MonskyCheck463F.sel_zero463F
#print axioms MonskyCheck463F.sel_pos463F
