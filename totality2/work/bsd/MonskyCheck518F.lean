/-
  bsd/MonskyCheck518F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 103401 ≤ n ≤ 103600, the lists of
  bsd/MonskyCheck518, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero518F   s₂(n) = 0 for every n in zeroList
    sel_pos518F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck518F
open MonskyCheck MonskyFast

def zeroList : List Nat := [103402, 103417, 103418, 103427, 103433, 103434, 103449, 103451, 103458, 103459, 103467, 103474, 103483, 103497, 103498, 103505, 103506, 103507, 103514, 103515, 103531, 103546, 103547, 103562, 103569, 103570, 103578, 103579, 103587, 103593, 103594]
def posList : List (Nat × Nat) := [(103403, 2), (103405, 3), (103406, 1), (103407, 1), (103409, 2), (103411, 2), (103413, 1), (103414, 1), (103415, 3), (103421, 1), (103422, 1), (103423, 1), (103426, 2), (103429, 3), (103430, 1), (103431, 1), (103435, 2), (103438, 1), (103441, 2), (103442, 2), (103445, 1), (103447, 3), (103453, 1), (103454, 1), (103457, 2), (103461, 1), (103463, 1), (103465, 2), (103466, 2), (103469, 1), (103470, 1), (103471, 1), (103477, 1), (103478, 1), (103479, 1), (103481, 2), (103485, 1), (103486, 1), (103487, 1), (103489, 2), (103490, 2), (103493, 1), (103494, 1), (103495, 1), (103501, 1), (103502, 3), (103503, 1), (103510, 1), (103511, 1), (103513, 2), (103517, 1), (103519, 1), (103521, 2), (103522, 2), (103523, 2), (103526, 1), (103529, 2), (103530, 2), (103533, 1), (103534, 1), (103535, 1), (103538, 2), (103539, 2), (103541, 1), (103542, 3), (103543, 1), (103549, 1), (103551, 1), (103553, 2), (103555, 2), (103557, 1), (103558, 3), (103559, 1), (103561, 2), (103565, 1), (103566, 1), (103567, 1), (103571, 2), (103573, 1), (103574, 1), (103577, 2), (103582, 1), (103583, 1), (103585, 2), (103589, 1), (103591, 1), (103595, 2), (103598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero518F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos518F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck518F

#print axioms MonskyCheck518F.sel_zero518F
#print axioms MonskyCheck518F.sel_pos518F
