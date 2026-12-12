/-
  bsd/MonskyCheck143F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 28401 ≤ n ≤ 28600, the lists of
  bsd/MonskyCheck143, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero143F   s₂(n) = 0 for every n in zeroList
    sel_pos143F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck143F
open MonskyCheck MonskyFast

def zeroList : List Nat := [28401, 28402, 28403, 28410, 28411, 28418, 28419, 28426, 28442, 28443, 28466, 28473, 28474, 28481, 28483, 28490, 28491, 28499, 28507, 28514, 28515, 28522, 28523, 28531, 28547, 28554, 28563, 28569, 28570, 28571, 28579, 28586, 28595]
def posList : List (Nat × Nat) := [(28405, 1), (28406, 1), (28407, 1), (28409, 2), (28414, 1), (28415, 1), (28417, 2), (28421, 3), (28423, 1), (28427, 2), (28429, 1), (28430, 1), (28433, 2), (28434, 2), (28437, 1), (28438, 3), (28439, 1), (28441, 2), (28445, 3), (28446, 1), (28447, 1), (28451, 2), (28453, 1), (28454, 1), (28455, 1), (28457, 2), (28459, 2), (28461, 1), (28462, 1), (28463, 1), (28465, 2), (28470, 1), (28471, 1), (28477, 1), (28478, 1), (28479, 1), (28482, 2), (28486, 1), (28487, 1), (28489, 2), (28493, 1), (28495, 3), (28497, 2), (28498, 2), (28501, 1), (28502, 1), (28505, 2), (28506, 2), (28509, 1), (28510, 1), (28511, 1), (28513, 2), (28517, 1), (28526, 1), (28527, 1), (28529, 2), (28533, 1), (28534, 1), (28535, 3), (28537, 2), (28538, 2), (28541, 1), (28542, 1), (28543, 1), (28545, 2), (28546, 2), (28549, 1), (28551, 1), (28553, 2), (28555, 2), (28558, 1), (28559, 1), (28562, 2), (28565, 3), (28573, 1), (28574, 1), (28578, 2), (28581, 1), (28582, 1), (28583, 1), (28585, 2), (28587, 2), (28589, 1), (28590, 1), (28591, 1), (28597, 1), (28598, 1), (28599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero143F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos143F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck143F

#print axioms MonskyCheck143F.sel_zero143F
#print axioms MonskyCheck143F.sel_pos143F
