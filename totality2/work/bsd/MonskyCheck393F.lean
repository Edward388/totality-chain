/-
  bsd/MonskyCheck393F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 78401 ≤ n ≤ 78600, the lists of
  bsd/MonskyCheck393, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero393F   s₂(n) = 0 for every n in zeroList
    sel_pos393F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck393F
open MonskyCheck MonskyFast

def zeroList : List Nat := [78402, 78403, 78411, 78427, 78457, 78458, 78459, 78467, 78474, 78491, 78505, 78506, 78513, 78514, 78515, 78522, 78530, 78531, 78537, 78539, 78545, 78546, 78555, 78562, 78563, 78571, 78578, 78586, 78587, 78594]
def posList : List (Nat × Nat) := [(78401, 2), (78405, 1), (78406, 1), (78407, 3), (78409, 4), (78410, 2), (78413, 1), (78414, 1), (78415, 1), (78418, 2), (78419, 2), (78421, 1), (78422, 3), (78423, 1), (78429, 1), (78430, 1), (78431, 1), (78433, 2), (78434, 2), (78437, 1), (78438, 3), (78439, 1), (78441, 2), (78442, 2), (78443, 2), (78445, 3), (78446, 1), (78447, 1), (78451, 2), (78454, 1), (78455, 1), (78461, 1), (78463, 1), (78465, 2), (78466, 2), (78469, 1), (78470, 1), (78473, 4), (78477, 1), (78478, 1), (78479, 1), (78481, 2), (78482, 2), (78483, 2), (78485, 1), (78486, 1), (78487, 1), (78490, 2), (78493, 1), (78494, 1), (78495, 1), (78497, 2), (78499, 2), (78501, 1), (78502, 1), (78503, 1), (78509, 1), (78510, 1), (78511, 1), (78517, 1), (78518, 1), (78519, 1), (78521, 4), (78523, 2), (78526, 3), (78527, 1), (78533, 1), (78535, 1), (78538, 2), (78541, 1), (78542, 1), (78549, 1), (78551, 1), (78553, 2), (78554, 2), (78557, 1), (78558, 1), (78559, 1), (78565, 1), (78566, 1), (78567, 1), (78569, 2), (78573, 1), (78574, 3), (78577, 2), (78581, 1), (78582, 1), (78583, 1), (78589, 1), (78590, 1), (78591, 1), (78593, 2), (78595, 2), (78598, 1), (78599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero393F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos393F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck393F

#print axioms MonskyCheck393F.sel_zero393F
#print axioms MonskyCheck393F.sel_pos393F
