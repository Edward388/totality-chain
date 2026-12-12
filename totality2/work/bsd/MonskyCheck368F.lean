/-
  bsd/MonskyCheck368F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 73401 ≤ n ≤ 73600, the lists of
  bsd/MonskyCheck368, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero368F   s₂(n) = 0 for every n in zeroList
    sel_pos368F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck368F
open MonskyCheck MonskyFast

def zeroList : List Nat := [73401, 73403, 73410, 73411, 73418, 73419, 73435, 73459, 73465, 73466, 73473, 73483, 73490, 73491, 73497, 73498, 73506, 73513, 73514, 73523, 73538, 73545, 73547, 73555, 73562, 73570, 73571, 73587]
def posList : List (Nat × Nat) := [(73405, 1), (73407, 1), (73409, 2), (73414, 1), (73415, 1), (73417, 2), (73421, 1), (73423, 1), (73426, 2), (73427, 2), (73429, 1), (73430, 1), (73433, 2), (73434, 2), (73437, 1), (73438, 3), (73439, 1), (73442, 2), (73443, 2), (73445, 1), (73446, 3), (73453, 1), (73454, 1), (73455, 1), (73457, 2), (73461, 1), (73462, 1), (73463, 1), (73469, 1), (73470, 1), (73471, 1), (73474, 4), (73477, 1), (73478, 1), (73479, 1), (73481, 2), (73482, 2), (73486, 1), (73487, 1), (73489, 2), (73493, 1), (73495, 1), (73499, 2), (73501, 1), (73502, 3), (73505, 4), (73507, 2), (73509, 1), (73510, 1), (73511, 1), (73517, 1), (73518, 1), (73519, 1), (73522, 2), (73526, 3), (73527, 1), (73529, 2), (73533, 1), (73534, 1), (73535, 1), (73537, 2), (73541, 1), (73542, 1), (73543, 1), (73546, 2), (73551, 1), (73553, 2), (73554, 2), (73558, 1), (73559, 3), (73561, 2), (73563, 2), (73565, 1), (73567, 1), (73569, 2), (73573, 1), (73574, 1), (73577, 2), (73578, 2), (73579, 2), (73581, 1), (73582, 1), (73583, 1), (73585, 2), (73586, 2), (73589, 1), (73590, 1), (73591, 1), (73594, 2), (73595, 4), (73597, 1), (73599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero368F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos368F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck368F

#print axioms MonskyCheck368F.sel_zero368F
#print axioms MonskyCheck368F.sel_pos368F
