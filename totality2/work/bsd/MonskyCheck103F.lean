/-
  bsd/MonskyCheck103F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 20401 ≤ n ≤ 20600, the lists of
  bsd/MonskyCheck103, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero103F   s₂(n) = 0 for every n in zeroList
    sel_pos103F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck103F
open MonskyCheck MonskyFast

def zeroList : List Nat := [20409, 20411, 20418, 20419, 20426, 20427, 20435, 20443, 20451, 20458, 20459, 20467, 20473, 20481, 20483, 20490, 20498, 20499, 20505, 20506, 20507, 20515, 20522, 20530, 20537, 20545, 20554, 20562, 20563, 20569, 20571, 20585, 20587, 20595]
def posList : List (Nat × Nat) := [(20401, 2), (20405, 1), (20406, 1), (20407, 1), (20410, 2), (20413, 1), (20414, 1), (20415, 1), (20417, 2), (20422, 1), (20423, 1), (20429, 1), (20431, 1), (20434, 2), (20437, 1), (20438, 3), (20441, 2), (20442, 2), (20445, 1), (20446, 1), (20447, 3), (20453, 1), (20454, 1), (20455, 1), (20461, 1), (20462, 1), (20463, 1), (20465, 2), (20469, 1), (20470, 1), (20471, 1), (20474, 2), (20477, 1), (20478, 1), (20479, 1), (20485, 1), (20486, 1), (20487, 1), (20489, 2), (20491, 2), (20494, 1), (20495, 1), (20497, 2), (20501, 1), (20503, 1), (20509, 1), (20510, 1), (20513, 2), (20514, 2), (20517, 1), (20518, 1), (20521, 2), (20523, 2), (20526, 1), (20527, 1), (20533, 1), (20534, 1), (20539, 2), (20541, 1), (20542, 1), (20543, 1), (20546, 2), (20549, 1), (20551, 1), (20553, 2), (20555, 2), (20557, 1), (20558, 1), (20559, 1), (20561, 2), (20566, 3), (20567, 1), (20573, 1), (20578, 2), (20579, 2), (20581, 1), (20582, 3), (20586, 2), (20589, 1), (20590, 1), (20591, 1), (20593, 2), (20594, 2), (20597, 1), (20598, 3), (20599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero103F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos103F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck103F

#print axioms MonskyCheck103F.sel_zero103F
#print axioms MonskyCheck103F.sel_pos103F
