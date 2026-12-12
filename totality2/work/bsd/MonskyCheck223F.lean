/-
  bsd/MonskyCheck223F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 44401 ≤ n ≤ 44600, the lists of
  bsd/MonskyCheck223, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero223F   s₂(n) = 0 for every n in zeroList
    sel_pos223F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck223F
open MonskyCheck MonskyFast

def zeroList : List Nat := [44409, 44411, 44418, 44427, 44434, 44435, 44441, 44457, 44458, 44466, 44481, 44483, 44490, 44491, 44498, 44499, 44507, 44515, 44522, 44529, 44530, 44531, 44538, 44547, 44553, 44554, 44561, 44562, 44563, 44570, 44571, 44579, 44587, 44593, 44594]
def posList : List (Nat × Nat) := [(44401, 2), (44405, 1), (44410, 2), (44413, 1), (44414, 1), (44417, 2), (44419, 2), (44421, 1), (44422, 1), (44423, 3), (44426, 2), (44429, 1), (44430, 1), (44431, 1), (44437, 1), (44438, 3), (44439, 1), (44445, 1), (44446, 3), (44449, 2), (44453, 1), (44454, 1), (44455, 1), (44459, 2), (44461, 3), (44462, 1), (44463, 1), (44465, 2), (44467, 2), (44470, 1), (44471, 3), (44473, 2), (44474, 2), (44477, 1), (44479, 1), (44482, 2), (44485, 1), (44486, 1), (44489, 4), (44493, 1), (44494, 1), (44495, 1), (44497, 2), (44501, 1), (44502, 3), (44503, 1), (44509, 1), (44510, 1), (44511, 1), (44513, 2), (44517, 1), (44518, 1), (44519, 1), (44526, 1), (44527, 1), (44533, 1), (44534, 1), (44535, 1), (44537, 2), (44539, 2), (44542, 1), (44543, 1), (44545, 2), (44546, 2), (44549, 1), (44551, 1), (44555, 2), (44557, 1), (44558, 1), (44565, 1), (44566, 1), (44567, 3), (44569, 2), (44574, 1), (44578, 2), (44581, 3), (44582, 1), (44583, 1), (44585, 2), (44589, 1), (44591, 1), (44597, 3), (44598, 1), (44599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero223F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos223F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck223F

#print axioms MonskyCheck223F.sel_zero223F
#print axioms MonskyCheck223F.sel_pos223F
