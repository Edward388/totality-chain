/-
  bsd/MonskyCheck268F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 53401 ≤ n ≤ 53600, the lists of
  bsd/MonskyCheck268, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero268F   s₂(n) = 0 for every n in zeroList
    sel_pos268F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck268F
open MonskyCheck MonskyFast

def zeroList : List Nat := [53402, 53403, 53411, 53417, 53418, 53419, 53427, 53434, 53435, 53449, 53457, 53466, 53467, 53481, 53499, 53507, 53513, 53515, 53538, 53546, 53547, 53553, 53561, 53562, 53578, 53585]
def posList : List (Nat × Nat) := [(53401, 2), (53405, 1), (53407, 1), (53409, 2), (53413, 1), (53414, 1), (53421, 1), (53422, 1), (53423, 3), (53426, 2), (53430, 1), (53431, 1), (53437, 1), (53438, 1), (53439, 1), (53441, 2), (53443, 2), (53445, 1), (53446, 1), (53447, 1), (53453, 1), (53454, 1), (53455, 1), (53458, 2), (53461, 3), (53462, 1), (53463, 1), (53470, 1), (53471, 1), (53473, 2), (53474, 2), (53477, 1), (53479, 1), (53483, 2), (53485, 1), (53486, 1), (53489, 4), (53490, 2), (53491, 2), (53493, 1), (53494, 1), (53495, 1), (53497, 2), (53498, 2), (53501, 1), (53502, 1), (53503, 1), (53506, 2), (53509, 3), (53510, 1), (53511, 1), (53517, 1), (53518, 1), (53519, 1), (53521, 2), (53522, 2), (53526, 3), (53527, 1), (53529, 2), (53530, 2), (53531, 2), (53533, 3), (53534, 1), (53535, 3), (53537, 2), (53539, 2), (53542, 1), (53543, 1), (53545, 2), (53549, 1), (53551, 1), (53554, 2), (53555, 2), (53558, 1), (53563, 2), (53565, 1), (53566, 1), (53567, 1), (53569, 2), (53570, 2), (53571, 2), (53574, 3), (53579, 2), (53581, 1), (53582, 3), (53583, 1), (53587, 2), (53589, 1), (53590, 1), (53591, 1), (53593, 2), (53594, 2), (53597, 1), (53598, 1), (53599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero268F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos268F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck268F

#print axioms MonskyCheck268F.sel_zero268F
#print axioms MonskyCheck268F.sel_pos268F
