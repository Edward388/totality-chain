/-
  bsd/MonskyCheck918F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 183401 ≤ n ≤ 183600, the lists of
  bsd/MonskyCheck918, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero918F   s₂(n) = 0 for every n in zeroList
    sel_pos918F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck918F
open MonskyCheck MonskyFast

def zeroList : List Nat := [183403, 183410, 183418, 183426, 183435, 183451, 183466, 183467, 183482, 183490, 183499, 183507, 183513, 183514, 183521, 183523, 183530, 183531, 183538, 183539, 183547, 183561, 183562, 183571, 183578, 183587, 183594, 183595]
def posList : List (Nat × Nat) := [(183401, 2), (183405, 1), (183406, 1), (183409, 2), (183413, 1), (183414, 1), (183415, 1), (183417, 2), (183419, 2), (183421, 1), (183422, 1), (183423, 1), (183427, 2), (183430, 1), (183431, 1), (183433, 2), (183434, 2), (183437, 1), (183439, 1), (183441, 2), (183442, 2), (183443, 2), (183445, 1), (183449, 2), (183453, 1), (183454, 1), (183455, 1), (183457, 2), (183458, 2), (183459, 2), (183461, 1), (183462, 3), (183463, 3), (183469, 1), (183470, 1), (183471, 1), (183473, 2), (183477, 3), (183478, 1), (183479, 1), (183481, 2), (183485, 1), (183486, 3), (183487, 1), (183489, 2), (183491, 2), (183493, 1), (183494, 1), (183495, 3), (183497, 2), (183498, 2), (183502, 1), (183503, 1), (183506, 2), (183509, 1), (183511, 1), (183517, 3), (183518, 1), (183522, 2), (183526, 1), (183527, 1), (183529, 2), (183533, 1), (183535, 1), (183541, 3), (183542, 1), (183543, 3), (183545, 2), (183549, 1), (183553, 2), (183558, 1), (183559, 1), (183565, 1), (183566, 1), (183567, 1), (183569, 2), (183570, 2), (183574, 1), (183577, 2), (183579, 2), (183581, 1), (183583, 3), (183585, 2), (183586, 2), (183589, 1), (183590, 1), (183593, 2), (183597, 1), (183598, 3), (183599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero918F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos918F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck918F

#print axioms MonskyCheck918F.sel_zero918F
#print axioms MonskyCheck918F.sel_pos918F
