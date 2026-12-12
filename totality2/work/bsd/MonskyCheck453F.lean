/-
  bsd/MonskyCheck453F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 90401 ≤ n ≤ 90600, the lists of
  bsd/MonskyCheck453, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero453F   s₂(n) = 0 for every n in zeroList
    sel_pos453F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck453F
open MonskyCheck MonskyFast

def zeroList : List Nat := [90403, 90409, 90411, 90417, 90418, 90426, 90427, 90435, 90443, 90474, 90483, 90497, 90498, 90499, 90505, 90515, 90521, 90523, 90537, 90539, 90546, 90547, 90553, 90555, 90561, 90570, 90586, 90587]
def posList : List (Nat × Nat) := [(90401, 2), (90402, 2), (90406, 1), (90407, 1), (90410, 2), (90413, 1), (90419, 2), (90421, 1), (90422, 1), (90429, 1), (90430, 1), (90431, 1), (90433, 2), (90434, 2), (90437, 1), (90438, 3), (90439, 1), (90442, 2), (90445, 3), (90446, 3), (90447, 1), (90449, 2), (90451, 2), (90453, 1), (90455, 1), (90458, 2), (90461, 1), (90462, 1), (90463, 1), (90465, 2), (90466, 2), (90467, 2), (90469, 1), (90470, 1), (90471, 1), (90473, 2), (90478, 1), (90479, 1), (90481, 2), (90482, 2), (90485, 1), (90487, 1), (90489, 2), (90490, 2), (90491, 2), (90493, 1), (90494, 1), (90501, 1), (90502, 1), (90507, 2), (90509, 1), (90510, 1), (90511, 1), (90514, 2), (90517, 3), (90518, 1), (90519, 1), (90526, 1), (90527, 1), (90529, 2), (90530, 2), (90533, 1), (90534, 1), (90535, 1), (90538, 2), (90541, 1), (90542, 1), (90543, 1), (90545, 2), (90551, 3), (90554, 2), (90557, 1), (90559, 1), (90562, 2), (90563, 2), (90565, 1), (90566, 1), (90571, 2), (90573, 1), (90574, 1), (90577, 2), (90578, 2), (90579, 2), (90581, 1), (90582, 1), (90583, 1), (90589, 3), (90590, 1), (90591, 1), (90595, 2), (90597, 3), (90598, 3), (90599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero453F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos453F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck453F

#print axioms MonskyCheck453F.sel_zero453F
#print axioms MonskyCheck453F.sel_pos453F
