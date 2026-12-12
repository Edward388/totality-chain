/-
  bsd/MonskyCheck418F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 83401 ≤ n ≤ 83600, the lists of
  bsd/MonskyCheck418, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero418F   s₂(n) = 0 for every n in zeroList
    sel_pos418F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck418F
open MonskyCheck MonskyFast

def zeroList : List Nat := [83402, 83409, 83418, 83427, 83434, 83442, 83443, 83459, 83481, 83483, 83491, 83506, 83514, 83515, 83523, 83530, 83531, 83546, 83553, 83555, 83562, 83563, 83570, 83571, 83577, 83578, 83579, 83586, 83587, 83593, 83595]
def posList : List (Nat × Nat) := [(83401, 2), (83405, 1), (83406, 1), (83407, 1), (83410, 2), (83411, 2), (83413, 1), (83414, 1), (83415, 3), (83417, 2), (83419, 2), (83422, 1), (83423, 1), (83426, 2), (83429, 1), (83431, 1), (83433, 2), (83435, 2), (83437, 1), (83438, 1), (83441, 2), (83445, 1), (83446, 3), (83449, 2), (83451, 2), (83453, 3), (83454, 1), (83455, 1), (83458, 2), (83461, 1), (83462, 1), (83463, 1), (83465, 2), (83467, 2), (83469, 1), (83470, 1), (83471, 1), (83473, 2), (83474, 2), (83477, 1), (83478, 1), (83479, 1), (83482, 2), (83485, 1), (83487, 1), (83489, 2), (83494, 1), (83495, 1), (83497, 2), (83498, 2), (83499, 2), (83501, 1), (83503, 3), (83505, 2), (83507, 2), (83510, 1), (83513, 2), (83517, 1), (83518, 1), (83519, 1), (83522, 2), (83526, 3), (83527, 1), (83533, 1), (83534, 1), (83535, 3), (83537, 2), (83539, 2), (83541, 1), (83542, 1), (83543, 1), (83549, 1), (83551, 1), (83554, 2), (83557, 1), (83558, 1), (83559, 1), (83561, 2), (83566, 1), (83567, 1), (83569, 2), (83573, 1), (83581, 1), (83585, 2), (83589, 3), (83590, 1), (83591, 1), (83597, 1), (83598, 1), (83599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero418F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos418F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck418F

#print axioms MonskyCheck418F.sel_zero418F
#print axioms MonskyCheck418F.sel_pos418F
