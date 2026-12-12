/-
  bsd/MonskyCheck333F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 66401 ≤ n ≤ 66600, the lists of
  bsd/MonskyCheck333, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero333F   s₂(n) = 0 for every n in zeroList
    sel_pos333F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck333F
open MonskyCheck MonskyFast

def zeroList : List Nat := [66403, 66410, 66418, 66419, 66426, 66434, 66435, 66441, 66442, 66443, 66467, 66473, 66481, 66482, 66490, 66491, 66498, 66499, 66505, 66506, 66513, 66515, 66521, 66523, 66530, 66531, 66563, 66570, 66571, 66579, 66585, 66587, 66594]
def posList : List (Nat × Nat) := [(66401, 2), (66405, 1), (66406, 1), (66407, 1), (66409, 2), (66413, 1), (66414, 1), (66415, 3), (66421, 1), (66422, 1), (66423, 1), (66427, 2), (66430, 1), (66431, 1), (66433, 2), (66437, 1), (66445, 1), (66446, 1), (66449, 2), (66451, 2), (66453, 1), (66454, 1), (66455, 1), (66457, 2), (66458, 2), (66459, 2), (66461, 1), (66462, 1), (66463, 1), (66466, 2), (66469, 3), (66471, 1), (66477, 1), (66478, 1), (66479, 1), (66485, 1), (66486, 1), (66487, 3), (66489, 2), (66494, 1), (66495, 1), (66497, 2), (66502, 3), (66503, 3), (66507, 2), (66509, 1), (66511, 1), (66514, 2), (66517, 1), (66518, 1), (66522, 2), (66526, 1), (66527, 1), (66529, 2), (66533, 1), (66534, 1), (66535, 1), (66538, 4), (66539, 2), (66541, 1), (66543, 1), (66545, 2), (66547, 2), (66549, 1), (66551, 1), (66553, 2), (66554, 2), (66557, 1), (66558, 1), (66559, 1), (66561, 2), (66562, 2), (66565, 1), (66566, 3), (66567, 1), (66569, 2), (66574, 1), (66577, 2), (66578, 2), (66581, 1), (66583, 1), (66589, 1), (66590, 1), (66593, 2), (66595, 2), (66597, 1), (66598, 1), (66599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero333F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos333F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck333F

#print axioms MonskyCheck333F.sel_zero333F
#print axioms MonskyCheck333F.sel_pos333F
