/-
  bsd/MonskyCheck743F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 148401 ≤ n ≤ 148600, the lists of
  bsd/MonskyCheck743, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero743F   s₂(n) = 0 for every n in zeroList
    sel_pos743F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck743F
open MonskyCheck MonskyFast

def zeroList : List Nat := [148403, 148409, 148411, 148427, 148435, 148442, 148443, 148449, 148451, 148458, 148459, 148465, 148466, 148483, 148489, 148497, 148505, 148507, 148522, 148523, 148530, 148531, 148538, 148539, 148555, 148562, 148569, 148571, 148578, 148579, 148586, 148587, 148593, 148595]
def posList : List (Nat × Nat) := [(148402, 2), (148405, 1), (148406, 1), (148407, 1), (148413, 1), (148414, 1), (148415, 1), (148417, 4), (148418, 2), (148422, 1), (148423, 1), (148426, 2), (148429, 1), (148430, 1), (148431, 1), (148433, 2), (148434, 2), (148438, 1), (148439, 1), (148441, 2), (148445, 1), (148447, 1), (148453, 1), (148454, 1), (148457, 2), (148461, 3), (148462, 1), (148463, 3), (148469, 1), (148471, 1), (148474, 2), (148477, 1), (148478, 1), (148479, 1), (148481, 2), (148485, 1), (148486, 1), (148487, 1), (148490, 2), (148493, 1), (148494, 1), (148495, 1), (148498, 2), (148499, 2), (148501, 1), (148502, 1), (148503, 1), (148506, 2), (148510, 1), (148511, 1), (148513, 2), (148514, 2), (148515, 2), (148517, 1), (148521, 2), (148529, 4), (148533, 1), (148534, 1), (148535, 1), (148537, 2), (148541, 3), (148542, 1), (148543, 1), (148547, 2), (148549, 1), (148553, 2), (148557, 1), (148558, 1), (148559, 1), (148561, 2), (148565, 1), (148566, 3), (148567, 1), (148570, 2), (148573, 1), (148574, 1), (148577, 2), (148582, 1), (148583, 3), (148585, 2), (148589, 1), (148591, 1), (148594, 2), (148597, 1), (148598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero743F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos743F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck743F

#print axioms MonskyCheck743F.sel_zero743F
#print axioms MonskyCheck743F.sel_pos743F
