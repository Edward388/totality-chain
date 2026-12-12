/-
  bsd/MonskyCheck248F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 49401 ≤ n ≤ 49600, the lists of
  bsd/MonskyCheck248, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero248F   s₂(n) = 0 for every n in zeroList
    sel_pos248F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck248F
open MonskyCheck MonskyFast

def zeroList : List Nat := [49411, 49418, 49426, 49427, 49434, 49435, 49442, 49443, 49451, 49458, 49459, 49466, 49467, 49474, 49483, 49497, 49498, 49499, 49506, 49513, 49514, 49521, 49522, 49523, 49530, 49531, 49547, 49555, 49562, 49570, 49577, 49578, 49585, 49587, 49595]
def posList : List (Nat × Nat) := [(49402, 2), (49403, 2), (49405, 5), (49406, 3), (49407, 1), (49409, 2), (49413, 1), (49414, 1), (49415, 1), (49417, 2), (49421, 1), (49422, 1), (49423, 1), (49429, 1), (49430, 1), (49431, 1), (49433, 2), (49438, 1), (49439, 1), (49445, 1), (49447, 1), (49449, 2), (49453, 3), (49454, 3), (49461, 1), (49462, 1), (49463, 1), (49465, 2), (49469, 1), (49470, 1), (49471, 1), (49477, 1), (49478, 1), (49479, 1), (49481, 2), (49485, 1), (49486, 1), (49487, 1), (49493, 1), (49494, 1), (49495, 1), (49501, 1), (49502, 1), (49503, 1), (49505, 2), (49507, 2), (49510, 1), (49511, 1), (49515, 2), (49519, 1), (49526, 1), (49529, 2), (49533, 1), (49534, 1), (49535, 1), (49537, 2), (49538, 2), (49541, 1), (49542, 3), (49543, 1), (49546, 2), (49549, 1), (49551, 1), (49553, 2), (49557, 1), (49558, 1), (49559, 1), (49561, 2), (49565, 1), (49566, 1), (49567, 1), (49569, 2), (49571, 2), (49573, 1), (49574, 1), (49579, 2), (49582, 1), (49583, 1), (49586, 2), (49589, 1), (49591, 1), (49593, 2), (49594, 2), (49597, 1), (49598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero248F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos248F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck248F

#print axioms MonskyCheck248F.sel_zero248F
#print axioms MonskyCheck248F.sel_pos248F
