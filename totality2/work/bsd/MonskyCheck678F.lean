/-
  bsd/MonskyCheck678F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 135401 ≤ n ≤ 135600, the lists of
  bsd/MonskyCheck678, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero678F   s₂(n) = 0 for every n in zeroList
    sel_pos678F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck678F
open MonskyCheck MonskyFast

def zeroList : List Nat := [135402, 135403, 135411, 135417, 135418, 135426, 135427, 135435, 135465, 135466, 135467, 135474, 135482, 135483, 135489, 135490, 135491, 135498, 135499, 135507, 135514, 135515, 135523, 135530, 135537, 135539, 135546, 135553, 135569, 135570, 135571, 135578, 135579, 135586, 135587, 135595]
def posList : List (Nat × Nat) := [(135406, 3), (135407, 1), (135409, 2), (135410, 2), (135413, 1), (135415, 1), (135419, 2), (135421, 1), (135422, 3), (135429, 1), (135430, 1), (135431, 1), (135433, 2), (135434, 2), (135437, 1), (135438, 1), (135439, 3), (135442, 4), (135443, 2), (135445, 1), (135446, 1), (135447, 1), (135449, 2), (135451, 2), (135453, 1), (135454, 1), (135455, 1), (135457, 2), (135458, 4), (135461, 1), (135462, 3), (135463, 1), (135469, 1), (135470, 1), (135471, 1), (135473, 4), (135478, 1), (135479, 1), (135481, 2), (135487, 3), (135493, 1), (135494, 1), (135497, 2), (135502, 1), (135503, 1), (135505, 4), (135506, 2), (135509, 1), (135510, 1), (135511, 1), (135517, 3), (135518, 1), (135519, 1), (135521, 2), (135526, 1), (135527, 1), (135529, 2), (135533, 1), (135535, 1), (135542, 1), (135543, 1), (135545, 2), (135547, 2), (135551, 1), (135554, 2), (135555, 2), (135557, 1), (135559, 1), (135561, 2), (135562, 2), (135563, 2), (135565, 1), (135566, 1), (135573, 1), (135574, 1), (135577, 2), (135581, 1), (135582, 1), (135589, 1), (135590, 1), (135591, 1), (135593, 2), (135597, 1), (135598, 1), (135599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero678F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos678F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck678F

#print axioms MonskyCheck678F.sel_zero678F
#print axioms MonskyCheck678F.sel_pos678F
