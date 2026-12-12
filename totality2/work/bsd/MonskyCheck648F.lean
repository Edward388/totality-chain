/-
  bsd/MonskyCheck648F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 129401 ≤ n ≤ 129600, the lists of
  bsd/MonskyCheck648, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero648F   s₂(n) = 0 for every n in zeroList
    sel_pos648F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck648F
open MonskyCheck MonskyFast

def zeroList : List Nat := [129403, 129410, 129417, 129418, 129419, 129427, 129434, 129442, 129443, 129451, 129459, 129466, 129473, 129481, 129482, 129491, 129498, 129499, 129513, 129515, 129522, 129523, 129530, 129539, 129547, 129554, 129562, 129569, 129577, 129578, 129579, 129587]
def posList : List (Nat × Nat) := [(129401, 2), (129405, 1), (129406, 1), (129407, 1), (129413, 1), (129414, 1), (129415, 1), (129421, 1), (129422, 1), (129423, 1), (129426, 2), (129431, 1), (129433, 2), (129435, 2), (129439, 1), (129441, 2), (129445, 3), (129446, 3), (129449, 2), (129453, 1), (129455, 1), (129457, 2), (129461, 1), (129462, 3), (129463, 1), (129467, 2), (129469, 1), (129471, 1), (129477, 1), (129478, 3), (129479, 1), (129485, 1), (129486, 1), (129487, 1), (129489, 2), (129490, 2), (129493, 1), (129494, 1), (129495, 1), (129497, 2), (129502, 1), (129503, 1), (129505, 2), (129506, 2), (129509, 1), (129511, 1), (129517, 1), (129518, 1), (129521, 2), (129526, 1), (129527, 1), (129529, 2), (129531, 2), (129533, 1), (129534, 1), (129535, 1), (129538, 2), (129541, 3), (129542, 1), (129543, 1), (129545, 2), (129549, 3), (129551, 1), (129553, 2), (129557, 1), (129558, 1), (129559, 1), (129561, 2), (129563, 2), (129565, 1), (129566, 1), (129567, 1), (129570, 2), (129571, 2), (129574, 1), (129581, 1), (129583, 1), (129585, 2), (129586, 2), (129589, 1), (129590, 1), (129593, 2), (129594, 2), (129595, 2), (129597, 1), (129598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero648F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos648F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck648F

#print axioms MonskyCheck648F.sel_zero648F
#print axioms MonskyCheck648F.sel_pos648F
