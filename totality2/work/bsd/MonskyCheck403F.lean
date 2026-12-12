/-
  bsd/MonskyCheck403F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 80401 ≤ n ≤ 80600, the lists of
  bsd/MonskyCheck403, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero403F   s₂(n) = 0 for every n in zeroList
    sel_pos403F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck403F
open MonskyCheck MonskyFast

def zeroList : List Nat := [80403, 80417, 80426, 80434, 80435, 80459, 80466, 80474, 80483, 80490, 80491, 80498, 80506, 80515, 80522, 80529, 80530, 80531, 80538, 80547, 80554, 80562, 80563, 80571, 80587, 80593, 80594]
def posList : List (Nat × Nat) := [(80401, 2), (80402, 2), (80405, 1), (80407, 1), (80410, 2), (80411, 2), (80413, 3), (80414, 1), (80418, 2), (80419, 2), (80421, 1), (80422, 1), (80423, 3), (80427, 2), (80429, 1), (80430, 1), (80431, 3), (80437, 1), (80438, 1), (80439, 1), (80441, 2), (80443, 2), (80445, 1), (80446, 1), (80447, 1), (80449, 2), (80453, 1), (80454, 1), (80455, 1), (80457, 2), (80461, 1), (80462, 1), (80463, 1), (80467, 2), (80470, 1), (80471, 1), (80473, 2), (80477, 1), (80479, 1), (80481, 2), (80482, 2), (80485, 1), (80486, 1), (80489, 2), (80493, 1), (80494, 1), (80495, 1), (80497, 2), (80499, 2), (80501, 1), (80502, 3), (80509, 1), (80510, 1), (80511, 1), (80513, 2), (80517, 1), (80518, 1), (80519, 3), (80521, 2), (80526, 1), (80527, 1), (80533, 3), (80534, 3), (80535, 1), (80537, 2), (80539, 2), (80542, 1), (80543, 3), (80545, 2), (80546, 2), (80549, 1), (80551, 1), (80553, 2), (80555, 2), (80557, 1), (80558, 1), (80561, 2), (80565, 1), (80566, 1), (80567, 1), (80569, 2), (80570, 2), (80573, 3), (80574, 1), (80578, 2), (80579, 2), (80581, 1), (80582, 1), (80583, 1), (80585, 2), (80589, 1), (80590, 1), (80591, 1), (80597, 1), (80598, 1), (80599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero403F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos403F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck403F

#print axioms MonskyCheck403F.sel_zero403F
#print axioms MonskyCheck403F.sel_pos403F
