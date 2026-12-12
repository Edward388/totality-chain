/-
  bsd/MonskyCheck1103F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 220401 ≤ n ≤ 220600, the lists of
  bsd/MonskyCheck1103, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1103F   s₂(n) = 0 for every n in zeroList
    sel_pos1103F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1103F
open MonskyCheck MonskyFast

def zeroList : List Nat := [220403, 220411, 220417, 220434, 220435, 220441, 220442, 220443, 220449, 220457, 220459, 220465, 220474, 220483, 220490, 220497, 220499, 220506, 220522, 220530, 220538, 220547, 220561, 220569, 220570, 220579, 220586, 220587]
def posList : List (Nat × Nat) := [(220405, 1), (220406, 3), (220407, 1), (220413, 1), (220414, 3), (220415, 1), (220418, 2), (220421, 1), (220422, 3), (220423, 1), (220426, 2), (220427, 2), (220429, 1), (220430, 1), (220431, 1), (220433, 2), (220438, 3), (220439, 3), (220445, 3), (220447, 1), (220453, 1), (220454, 1), (220458, 2), (220461, 1), (220463, 3), (220466, 2), (220467, 2), (220469, 1), (220470, 1), (220471, 1), (220477, 1), (220478, 3), (220479, 1), (220481, 2), (220485, 1), (220486, 1), (220487, 1), (220489, 2), (220493, 1), (220494, 1), (220495, 1), (220498, 2), (220501, 1), (220502, 1), (220503, 1), (220505, 2), (220510, 1), (220511, 1), (220513, 2), (220514, 2), (220515, 4), (220517, 1), (220519, 1), (220521, 2), (220523, 2), (220526, 1), (220529, 2), (220531, 2), (220533, 1), (220534, 1), (220535, 1), (220537, 2), (220539, 2), (220541, 3), (220542, 1), (220543, 1), (220546, 2), (220551, 1), (220553, 2), (220555, 2), (220557, 1), (220558, 1), (220559, 1), (220562, 2), (220565, 1), (220566, 1), (220567, 3), (220573, 1), (220574, 1), (220577, 2), (220578, 2), (220582, 1), (220585, 4), (220589, 1), (220591, 1), (220594, 2), (220595, 2), (220597, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1103F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1103F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1103F

#print axioms MonskyCheck1103F.sel_zero1103F
#print axioms MonskyCheck1103F.sel_pos1103F
