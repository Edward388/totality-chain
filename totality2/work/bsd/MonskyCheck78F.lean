/-
  bsd/MonskyCheck78F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 15401 ≤ n ≤ 15600, the lists of
  bsd/MonskyCheck78, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero78F   s₂(n) = 0 for every n in zeroList
    sel_pos78F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck78F
open MonskyCheck MonskyFast

def zeroList : List Nat := [15402, 15409, 15411, 15418, 15419, 15427, 15433, 15434, 15441, 15443, 15451, 15458, 15459, 15466, 15467, 15474, 15482, 15490, 15505, 15513, 15514, 15521, 15522, 15530, 15537, 15554, 15555, 15562, 15563, 15571, 15578, 15587, 15594]
def posList : List (Nat × Nat) := [(15401, 2), (15403, 2), (15405, 1), (15406, 1), (15407, 3), (15410, 2), (15413, 1), (15414, 1), (15415, 1), (15421, 1), (15422, 1), (15423, 3), (15429, 1), (15430, 1), (15431, 1), (15437, 1), (15438, 1), (15439, 1), (15442, 2), (15445, 3), (15446, 1), (15447, 1), (15449, 2), (15454, 1), (15455, 1), (15457, 2), (15461, 1), (15465, 2), (15469, 1), (15470, 1), (15473, 2), (15477, 1), (15478, 1), (15479, 3), (15481, 2), (15483, 2), (15485, 1), (15486, 1), (15487, 1), (15491, 2), (15493, 1), (15494, 1), (15495, 1), (15497, 2), (15499, 2), (15501, 1), (15502, 1), (15503, 1), (15506, 2), (15509, 3), (15510, 1), (15511, 1), (15515, 2), (15517, 1), (15518, 1), (15519, 1), (15526, 1), (15527, 1), (15529, 2), (15531, 2), (15535, 1), (15538, 4), (15539, 2), (15541, 1), (15542, 1), (15545, 2), (15546, 2), (15547, 2), (15549, 3), (15551, 1), (15553, 2), (15557, 1), (15558, 3), (15559, 1), (15565, 1), (15566, 1), (15567, 1), (15569, 2), (15573, 1), (15574, 1), (15577, 2), (15581, 1), (15583, 1), (15585, 2), (15586, 2), (15589, 1), (15590, 1), (15591, 1), (15593, 2), (15595, 2), (15598, 1), (15599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero78F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos78F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck78F

#print axioms MonskyCheck78F.sel_zero78F
#print axioms MonskyCheck78F.sel_pos78F
