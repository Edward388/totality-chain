/-
  bsd/MonskyCheck93F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 18401 ≤ n ≤ 18600, the lists of
  bsd/MonskyCheck93, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero93F   s₂(n) = 0 for every n in zeroList
    sel_pos93F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck93F
open MonskyCheck MonskyFast

def zeroList : List Nat := [18402, 18426, 18427, 18434, 18435, 18442, 18443, 18449, 18451, 18458, 18467, 18474, 18483, 18489, 18498, 18499, 18523, 18537, 18539, 18547, 18554, 18555, 18563, 18570, 18579, 18586, 18587]
def posList : List (Nat × Nat) := [(18401, 2), (18403, 2), (18406, 1), (18407, 1), (18409, 4), (18410, 2), (18413, 1), (18415, 1), (18417, 2), (18418, 2), (18419, 2), (18422, 1), (18429, 1), (18430, 1), (18431, 3), (18433, 2), (18437, 1), (18438, 1), (18439, 1), (18445, 1), (18446, 1), (18447, 1), (18453, 1), (18454, 1), (18455, 1), (18457, 2), (18461, 1), (18462, 1), (18463, 1), (18465, 2), (18466, 2), (18469, 1), (18470, 1), (18471, 1), (18478, 1), (18479, 3), (18481, 2), (18482, 2), (18485, 1), (18487, 1), (18493, 1), (18494, 1), (18497, 2), (18501, 1), (18503, 1), (18505, 2), (18506, 2), (18507, 2), (18509, 1), (18510, 1), (18511, 1), (18514, 2), (18517, 1), (18518, 1), (18519, 1), (18521, 2), (18526, 1), (18527, 3), (18529, 2), (18530, 2), (18533, 1), (18534, 1), (18535, 1), (18538, 2), (18541, 1), (18542, 3), (18543, 1), (18545, 2), (18546, 2), (18551, 1), (18553, 2), (18557, 1), (18559, 1), (18561, 2), (18562, 2), (18565, 1), (18566, 1), (18569, 2), (18573, 1), (18574, 1), (18577, 2), (18578, 2), (18581, 1), (18582, 1), (18583, 1), (18589, 1), (18591, 1), (18593, 2), (18595, 2), (18597, 1), (18598, 1), (18599, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero93F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos93F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck93F

#print axioms MonskyCheck93F.sel_zero93F
#print axioms MonskyCheck93F.sel_pos93F
