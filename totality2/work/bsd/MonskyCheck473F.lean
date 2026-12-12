/-
  bsd/MonskyCheck473F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 94401 ≤ n ≤ 94600, the lists of
  bsd/MonskyCheck473, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero473F   s₂(n) = 0 for every n in zeroList
    sel_pos473F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck473F
open MonskyCheck MonskyFast

def zeroList : List Nat := [94403, 94411, 94427, 94434, 94435, 94442, 94443, 94457, 94458, 94459, 94465, 94466, 94474, 94481, 94483, 94490, 94497, 94498, 94499, 94507, 94514, 94523, 94530, 94531, 94538, 94547, 94562, 94569, 94577, 94578, 94586, 94593]
def posList : List (Nat × Nat) := [(94402, 2), (94405, 3), (94406, 1), (94407, 1), (94409, 2), (94413, 1), (94414, 1), (94415, 1), (94417, 2), (94418, 2), (94421, 1), (94422, 1), (94426, 2), (94429, 1), (94430, 1), (94431, 1), (94433, 2), (94438, 1), (94439, 1), (94441, 2), (94445, 1), (94447, 1), (94449, 2), (94451, 2), (94453, 3), (94454, 1), (94462, 1), (94463, 1), (94467, 2), (94469, 3), (94470, 1), (94477, 1), (94478, 3), (94479, 1), (94485, 1), (94486, 1), (94487, 1), (94489, 2), (94493, 1), (94494, 1), (94495, 1), (94502, 1), (94505, 4), (94506, 2), (94510, 1), (94511, 1), (94513, 2), (94515, 2), (94517, 1), (94519, 1), (94522, 2), (94526, 3), (94529, 2), (94533, 1), (94534, 1), (94535, 1), (94537, 2), (94539, 2), (94541, 1), (94542, 1), (94543, 1), (94546, 4), (94549, 1), (94551, 1), (94553, 2), (94555, 2), (94557, 1), (94558, 1), (94559, 1), (94561, 2), (94565, 1), (94566, 1), (94567, 1), (94571, 2), (94573, 1), (94574, 1), (94579, 2), (94583, 1), (94585, 2), (94587, 2), (94589, 1), (94591, 1), (94594, 2), (94595, 2), (94597, 1), (94598, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero473F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos473F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck473F

#print axioms MonskyCheck473F.sel_zero473F
#print axioms MonskyCheck473F.sel_pos473F
