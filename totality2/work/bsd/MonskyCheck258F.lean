/-
  bsd/MonskyCheck258F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 51401 ≤ n ≤ 51600, the lists of
  bsd/MonskyCheck258, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero258F   s₂(n) = 0 for every n in zeroList
    sel_pos258F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck258F
open MonskyCheck MonskyFast

def zeroList : List Nat := [51402, 51410, 51418, 51419, 51427, 51433, 51434, 51441, 51443, 51458, 51459, 51465, 51466, 51474, 51482, 51490, 51513, 51514, 51515, 51523, 51530, 51531, 51537, 51539, 51547, 51554, 51563, 51571, 51578, 51594, 51595]
def posList : List (Nat × Nat) := [(51403, 2), (51405, 1), (51406, 1), (51407, 1), (51409, 2), (51411, 2), (51413, 1), (51414, 3), (51415, 1), (51421, 1), (51422, 1), (51423, 1), (51429, 1), (51430, 1), (51431, 1), (51437, 1), (51438, 1), (51439, 1), (51445, 3), (51446, 1), (51447, 1), (51449, 2), (51451, 2), (51454, 1), (51455, 3), (51457, 2), (51461, 1), (51463, 1), (51467, 2), (51469, 1), (51470, 1), (51473, 2), (51477, 1), (51478, 1), (51479, 1), (51481, 2), (51485, 1), (51486, 1), (51487, 1), (51491, 2), (51493, 3), (51494, 1), (51495, 1), (51497, 2), (51501, 1), (51502, 1), (51503, 1), (51505, 2), (51506, 2), (51509, 1), (51510, 1), (51511, 1), (51517, 1), (51518, 1), (51519, 1), (51521, 2), (51522, 2), (51526, 1), (51527, 1), (51533, 1), (51535, 1), (51538, 4), (51541, 1), (51542, 1), (51549, 1), (51551, 1), (51553, 2), (51555, 2), (51557, 1), (51558, 1), (51559, 3), (51562, 2), (51565, 1), (51566, 1), (51567, 1), (51569, 2), (51573, 1), (51574, 3), (51577, 2), (51581, 1), (51582, 1), (51583, 1), (51585, 2), (51586, 2), (51587, 2), (51589, 1), (51590, 3), (51591, 1), (51593, 2), (51598, 1), (51599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero258F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos258F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck258F

#print axioms MonskyCheck258F.sel_zero258F
#print axioms MonskyCheck258F.sel_pos258F
