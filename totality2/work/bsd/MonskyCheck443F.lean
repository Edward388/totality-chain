/-
  bsd/MonskyCheck443F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 88401 ≤ n ≤ 88600, the lists of
  bsd/MonskyCheck443, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero443F   s₂(n) = 0 for every n in zeroList
    sel_pos443F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck443F
open MonskyCheck MonskyFast

def zeroList : List Nat := [88401, 88403, 88409, 88411, 88418, 88427, 88435, 88441, 88442, 88449, 88458, 88467, 88473, 88482, 88483, 88489, 88499, 88507, 88523, 88530, 88531, 88538, 88545, 88547, 88561, 88563, 88570, 88579, 88585, 88586, 88593, 88594, 88595]
def posList : List (Nat × Nat) := [(88402, 2), (88405, 3), (88406, 1), (88410, 2), (88413, 1), (88414, 1), (88415, 1), (88417, 2), (88419, 2), (88421, 3), (88422, 3), (88423, 1), (88426, 2), (88429, 1), (88430, 1), (88431, 1), (88433, 2), (88437, 1), (88438, 1), (88439, 1), (88446, 1), (88447, 1), (88453, 3), (88454, 1), (88455, 1), (88457, 2), (88459, 2), (88462, 1), (88463, 1), (88465, 4), (88466, 2), (88469, 1), (88471, 1), (88474, 2), (88477, 1), (88478, 1), (88481, 2), (88485, 1), (88486, 1), (88487, 1), (88490, 2), (88491, 2), (88493, 1), (88495, 3), (88498, 2), (88501, 1), (88502, 5), (88503, 1), (88505, 2), (88509, 1), (88510, 1), (88511, 1), (88513, 2), (88514, 2), (88517, 1), (88518, 1), (88519, 3), (88521, 2), (88522, 2), (88526, 1), (88527, 1), (88529, 2), (88534, 1), (88535, 1), (88537, 2), (88539, 2), (88541, 3), (88546, 2), (88549, 1), (88553, 2), (88554, 2), (88555, 4), (88557, 1), (88558, 1), (88559, 1), (88562, 2), (88565, 1), (88566, 1), (88567, 3), (88571, 2), (88573, 1), (88574, 1), (88577, 2), (88581, 1), (88582, 1), (88583, 1), (88589, 1), (88590, 1), (88591, 1), (88597, 1), (88598, 1), (88599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero443F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos443F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck443F

#print axioms MonskyCheck443F.sel_zero443F
#print axioms MonskyCheck443F.sel_pos443F
