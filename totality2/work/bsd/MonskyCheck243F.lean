/-
  bsd/MonskyCheck243F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 48401 ≤ n ≤ 48600, the lists of
  bsd/MonskyCheck243, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero243F   s₂(n) = 0 for every n in zeroList
    sel_pos243F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck243F
open MonskyCheck MonskyFast

def zeroList : List Nat := [48403, 48417, 48418, 48426, 48427, 48433, 48434, 48442, 48443, 48458, 48459, 48466, 48467, 48489, 48491, 48498, 48506, 48513, 48515, 48523, 48530, 48539, 48545, 48561, 48563, 48571, 48578, 48579]
def posList : List (Nat × Nat) := [(48401, 2), (48405, 1), (48406, 1), (48407, 1), (48409, 2), (48410, 2), (48413, 1), (48414, 1), (48415, 1), (48419, 2), (48421, 3), (48422, 1), (48423, 1), (48430, 1), (48431, 1), (48435, 2), (48437, 1), (48439, 1), (48441, 2), (48445, 3), (48446, 1), (48449, 2), (48451, 2), (48453, 1), (48454, 1), (48455, 3), (48457, 2), (48462, 1), (48463, 1), (48469, 1), (48470, 1), (48471, 1), (48473, 2), (48477, 1), (48478, 1), (48479, 1), (48481, 2), (48482, 2), (48485, 1), (48486, 1), (48487, 1), (48490, 2), (48493, 1), (48494, 1), (48495, 1), (48497, 2), (48499, 2), (48502, 1), (48505, 4), (48507, 2), (48509, 1), (48511, 1), (48514, 2), (48517, 3), (48518, 3), (48522, 2), (48526, 1), (48527, 1), (48529, 2), (48531, 2), (48533, 1), (48534, 3), (48535, 1), (48538, 2), (48541, 1), (48542, 1), (48543, 1), (48547, 2), (48549, 1), (48551, 1), (48553, 2), (48554, 2), (48557, 1), (48558, 1), (48562, 2), (48565, 1), (48566, 1), (48567, 1), (48569, 4), (48570, 2), (48574, 1), (48577, 2), (48581, 3), (48583, 1), (48585, 2), (48586, 2), (48587, 2), (48589, 1), (48590, 1), (48593, 2), (48594, 2), (48595, 2), (48597, 3), (48599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero243F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos243F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck243F

#print axioms MonskyCheck243F.sel_zero243F
#print axioms MonskyCheck243F.sel_pos243F
