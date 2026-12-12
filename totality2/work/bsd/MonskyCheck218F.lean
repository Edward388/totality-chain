/-
  bsd/MonskyCheck218F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 43401 ≤ n ≤ 43600, the lists of
  bsd/MonskyCheck218, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero218F   s₂(n) = 0 for every n in zeroList
    sel_pos218F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck218F
open MonskyCheck MonskyFast

def zeroList : List Nat := [43402, 43403, 43409, 43411, 43417, 43419, 43427, 43451, 43458, 43459, 43466, 43467, 43483, 43490, 43499, 43505, 43514, 43529, 43531, 43538, 43539, 43545, 43546, 43547, 43570, 43571, 43579, 43585, 43586, 43594]
def posList : List (Nat × Nat) := [(43401, 2), (43405, 3), (43406, 1), (43410, 2), (43413, 1), (43415, 1), (43418, 2), (43421, 1), (43422, 1), (43423, 1), (43426, 2), (43429, 1), (43430, 1), (43431, 1), (43435, 4), (43437, 1), (43438, 1), (43441, 2), (43442, 2), (43445, 3), (43446, 1), (43447, 3), (43449, 2), (43453, 1), (43454, 1), (43455, 1), (43457, 2), (43462, 1), (43465, 2), (43469, 1), (43471, 1), (43473, 2), (43474, 2), (43477, 1), (43478, 1), (43481, 2), (43482, 2), (43485, 1), (43486, 3), (43487, 1), (43489, 2), (43491, 2), (43493, 1), (43494, 1), (43495, 1), (43498, 2), (43501, 3), (43502, 1), (43503, 1), (43507, 2), (43509, 1), (43510, 1), (43511, 1), (43513, 2), (43517, 1), (43518, 1), (43519, 3), (43521, 2), (43522, 2), (43523, 2), (43526, 1), (43527, 1), (43530, 2), (43534, 1), (43535, 1), (43537, 2), (43541, 1), (43543, 1), (43549, 1), (43553, 4), (43554, 2), (43555, 4), (43557, 1), (43558, 1), (43559, 1), (43562, 2), (43563, 2), (43565, 1), (43566, 1), (43567, 1), (43573, 1), (43574, 1), (43577, 2), (43581, 1), (43582, 1), (43583, 1), (43589, 1), (43590, 1), (43591, 1), (43593, 2), (43595, 2), (43597, 1), (43598, 1), (43599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero218F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos218F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck218F

#print axioms MonskyCheck218F.sel_zero218F
#print axioms MonskyCheck218F.sel_pos218F
