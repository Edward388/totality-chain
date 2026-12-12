/-
  bsd/MonskyCheck303F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 60401 ≤ n ≤ 60600, the lists of
  bsd/MonskyCheck303, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero303F   s₂(n) = 0 for every n in zeroList
    sel_pos303F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck303F
open MonskyCheck MonskyFast

def zeroList : List Nat := [60402, 60403, 60419, 60427, 60441, 60443, 60458, 60459, 60465, 60467, 60499, 60506, 60522, 60530, 60531, 60538, 60539, 60546, 60547, 60553, 60555, 60562, 60571, 60577, 60585, 60586, 60587, 60594]
def posList : List (Nat × Nat) := [(60405, 1), (60406, 1), (60407, 1), (60409, 2), (60410, 2), (60411, 2), (60413, 1), (60414, 1), (60415, 3), (60418, 4), (60421, 1), (60422, 1), (60423, 1), (60429, 1), (60430, 1), (60431, 1), (60433, 2), (60434, 2), (60437, 1), (60438, 1), (60439, 1), (60442, 2), (60445, 1), (60446, 1), (60447, 1), (60449, 2), (60451, 2), (60454, 1), (60455, 1), (60457, 2), (60461, 1), (60463, 1), (60469, 3), (60470, 1), (60473, 2), (60474, 2), (60477, 1), (60478, 1), (60479, 1), (60481, 2), (60482, 2), (60483, 2), (60485, 1), (60486, 1), (60487, 1), (60490, 2), (60491, 2), (60493, 1), (60494, 1), (60495, 1), (60497, 2), (60501, 1), (60503, 1), (60505, 2), (60509, 1), (60510, 1), (60511, 1), (60513, 2), (60514, 2), (60517, 1), (60518, 1), (60519, 1), (60521, 2), (60523, 2), (60526, 1), (60527, 1), (60529, 2), (60533, 1), (60535, 1), (60537, 2), (60541, 3), (60542, 1), (60545, 2), (60549, 1), (60551, 3), (60554, 2), (60557, 1), (60558, 1), (60559, 1), (60563, 2), (60565, 1), (60566, 3), (60567, 1), (60569, 2), (60573, 1), (60574, 3), (60578, 2), (60581, 3), (60582, 1), (60583, 1), (60589, 1), (60590, 1), (60591, 1), (60593, 2), (60595, 2), (60598, 3), (60599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero303F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos303F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck303F

#print axioms MonskyCheck303F.sel_zero303F
#print axioms MonskyCheck303F.sel_pos303F
