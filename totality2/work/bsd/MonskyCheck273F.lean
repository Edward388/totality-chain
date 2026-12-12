/-
  bsd/MonskyCheck273F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 54401 ≤ n ≤ 54600, the lists of
  bsd/MonskyCheck273, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero273F   s₂(n) = 0 for every n in zeroList
    sel_pos273F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck273F
open MonskyCheck MonskyFast

def zeroList : List Nat := [54402, 54403, 54411, 54419, 54435, 54442, 54443, 54451, 54457, 54481, 54483, 54489, 54498, 54499, 54506, 54515, 54523, 54530, 54538, 54539, 54546, 54547, 54554, 54555, 54561, 54563, 54570, 54578, 54579]
def posList : List (Nat × Nat) := [(54401, 2), (54406, 3), (54407, 1), (54409, 2), (54410, 2), (54413, 1), (54415, 1), (54417, 2), (54421, 1), (54422, 1), (54426, 2), (54427, 2), (54429, 1), (54430, 1), (54431, 1), (54433, 2), (54434, 2), (54437, 1), (54438, 1), (54445, 3), (54446, 3), (54447, 1), (54449, 2), (54453, 1), (54454, 1), (54455, 1), (54458, 2), (54461, 1), (54462, 3), (54463, 1), (54465, 2), (54466, 4), (54467, 2), (54469, 1), (54470, 1), (54471, 1), (54473, 2), (54474, 2), (54478, 1), (54479, 1), (54482, 2), (54485, 1), (54490, 2), (54491, 2), (54493, 1), (54494, 1), (54497, 2), (54501, 1), (54502, 1), (54503, 1), (54505, 2), (54507, 2), (54509, 1), (54510, 1), (54514, 2), (54517, 1), (54518, 1), (54519, 1), (54521, 2), (54526, 1), (54527, 1), (54529, 2), (54533, 1), (54534, 1), (54535, 1), (54541, 1), (54542, 1), (54543, 1), (54545, 2), (54551, 3), (54553, 4), (54557, 3), (54559, 1), (54562, 2), (54565, 1), (54566, 1), (54569, 2), (54573, 1), (54574, 1), (54577, 2), (54581, 1), (54582, 1), (54583, 1), (54589, 1), (54590, 1), (54591, 1), (54593, 2), (54595, 2), (54597, 1), (54598, 1), (54599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero273F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos273F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck273F

#print axioms MonskyCheck273F.sel_zero273F
#print axioms MonskyCheck273F.sel_pos273F
