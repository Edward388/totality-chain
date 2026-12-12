/-
  bsd/MonskyCheck358F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 71401 ≤ n ≤ 71600, the lists of
  bsd/MonskyCheck358, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero358F   s₂(n) = 0 for every n in zeroList
    sel_pos358F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck358F
open MonskyCheck MonskyFast

def zeroList : List Nat := [71401, 71402, 71403, 71409, 71411, 71419, 71427, 71434, 71443, 71449, 71457, 71459, 71474, 71481, 71483, 71489, 71497, 71515, 71522, 71529, 71530, 71538, 71546, 71563, 71570, 71579, 71585, 71587, 71594]
def posList : List (Nat × Nat) := [(71405, 3), (71410, 2), (71413, 1), (71414, 1), (71417, 4), (71418, 2), (71421, 1), (71422, 1), (71423, 1), (71426, 2), (71429, 1), (71430, 1), (71431, 1), (71435, 2), (71437, 1), (71438, 3), (71439, 1), (71441, 2), (71445, 1), (71446, 3), (71447, 1), (71453, 1), (71454, 1), (71455, 1), (71458, 2), (71461, 1), (71462, 1), (71463, 1), (71465, 2), (71466, 2), (71467, 2), (71470, 1), (71471, 1), (71473, 2), (71477, 1), (71479, 1), (71482, 2), (71486, 1), (71490, 2), (71493, 1), (71494, 1), (71495, 3), (71498, 2), (71499, 2), (71501, 1), (71502, 1), (71503, 1), (71506, 2), (71507, 2), (71509, 1), (71510, 1), (71513, 2), (71517, 3), (71518, 1), (71519, 1), (71521, 2), (71526, 1), (71527, 1), (71531, 2), (71533, 1), (71534, 3), (71535, 1), (71537, 2), (71539, 2), (71542, 1), (71543, 1), (71545, 4), (71547, 2), (71549, 1), (71551, 1), (71553, 2), (71554, 2), (71555, 2), (71557, 1), (71558, 1), (71561, 2), (71562, 2), (71565, 1), (71566, 1), (71567, 1), (71569, 2), (71571, 2), (71573, 1), (71574, 1), (71578, 2), (71581, 1), (71582, 1), (71583, 1), (71590, 1), (71591, 1), (71593, 2), (71597, 1), (71598, 1), (71599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero358F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos358F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck358F

#print axioms MonskyCheck358F.sel_zero358F
#print axioms MonskyCheck358F.sel_pos358F
