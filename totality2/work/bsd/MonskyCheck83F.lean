/-
  bsd/MonskyCheck83F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 16401 ≤ n ≤ 16600, the lists of
  bsd/MonskyCheck83, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero83F   s₂(n) = 0 for every n in zeroList
    sel_pos83F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck83F
open MonskyCheck MonskyFast

def zeroList : List Nat := [16401, 16402, 16403, 16410, 16411, 16427, 16435, 16442, 16449, 16451, 16458, 16459, 16467, 16474, 16489, 16490, 16499, 16521, 16522, 16523, 16538, 16545, 16547, 16554, 16555, 16570, 16586, 16593]
def posList : List (Nat × Nat) := [(16405, 1), (16406, 1), (16409, 2), (16413, 1), (16414, 1), (16417, 2), (16418, 2), (16419, 2), (16421, 1), (16422, 1), (16423, 1), (16426, 2), (16429, 1), (16430, 1), (16431, 1), (16433, 2), (16437, 1), (16438, 1), (16439, 3), (16441, 4), (16445, 1), (16446, 1), (16447, 1), (16453, 1), (16454, 1), (16455, 1), (16457, 2), (16462, 1), (16463, 1), (16465, 2), (16466, 2), (16469, 1), (16471, 1), (16477, 1), (16478, 1), (16481, 2), (16482, 2), (16483, 2), (16485, 1), (16486, 1), (16487, 1), (16491, 2), (16493, 1), (16494, 1), (16495, 1), (16498, 2), (16501, 1), (16502, 1), (16503, 1), (16505, 2), (16507, 2), (16509, 1), (16510, 1), (16511, 1), (16514, 2), (16517, 1), (16518, 1), (16519, 1), (16526, 1), (16527, 1), (16529, 2), (16530, 2), (16531, 2), (16534, 1), (16535, 1), (16537, 2), (16539, 2), (16541, 1), (16543, 3), (16546, 2), (16549, 1), (16553, 2), (16557, 1), (16558, 1), (16559, 1), (16561, 2), (16563, 2), (16565, 1), (16566, 1), (16567, 1), (16571, 2), (16573, 1), (16574, 1), (16579, 2), (16581, 1), (16582, 1), (16583, 3), (16585, 2), (16589, 1), (16590, 1), (16591, 3), (16594, 2), (16595, 2), (16597, 1), (16598, 3), (16599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero83F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos83F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck83F

#print axioms MonskyCheck83F.sel_zero83F
#print axioms MonskyCheck83F.sel_pos83F
