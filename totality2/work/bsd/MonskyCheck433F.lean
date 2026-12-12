/-
  bsd/MonskyCheck433F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 86401 ≤ n ≤ 86600, the lists of
  bsd/MonskyCheck433, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero433F   s₂(n) = 0 for every n in zeroList
    sel_pos433F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck433F
open MonskyCheck MonskyFast

def zeroList : List Nat := [86403, 86442, 86449, 86451, 86457, 86459, 86466, 86467, 86473, 86474, 86482, 86483, 86491, 86497, 86498, 86506, 86507, 86514, 86522, 86523, 86529, 86530, 86531, 86537, 86539, 86546, 86547, 86555, 86563, 86570, 86577, 86579, 86586, 86587, 86594, 86595]
def posList : List (Nat × Nat) := [(86401, 2), (86402, 2), (86405, 1), (86406, 3), (86407, 3), (86410, 2), (86413, 1), (86414, 1), (86415, 1), (86417, 2), (86419, 2), (86421, 1), (86422, 1), (86423, 1), (86426, 2), (86429, 1), (86430, 1), (86431, 1), (86433, 2), (86434, 2), (86435, 2), (86437, 3), (86438, 1), (86439, 1), (86441, 2), (86443, 2), (86446, 1), (86447, 1), (86453, 1), (86455, 1), (86458, 2), (86461, 1), (86462, 1), (86465, 2), (86469, 1), (86470, 1), (86471, 1), (86477, 1), (86478, 1), (86479, 3), (86486, 3), (86487, 1), (86489, 2), (86493, 1), (86494, 1), (86495, 1), (86501, 1), (86502, 1), (86503, 3), (86505, 2), (86509, 1), (86510, 1), (86511, 1), (86513, 2), (86518, 1), (86519, 3), (86521, 2), (86527, 3), (86533, 1), (86538, 2), (86541, 1), (86542, 1), (86543, 1), (86545, 2), (86549, 1), (86551, 3), (86554, 2), (86557, 3), (86558, 3), (86559, 1), (86561, 2), (86565, 1), (86566, 1), (86567, 1), (86569, 2), (86573, 1), (86574, 1), (86578, 4), (86581, 1), (86582, 1), (86585, 2), (86590, 1), (86591, 1), (86593, 2), (86597, 1), (86599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero433F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos433F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck433F

#print axioms MonskyCheck433F.sel_zero433F
#print axioms MonskyCheck433F.sel_pos433F
