/-
  bsd/MonskyCheck153F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 30401 ≤ n ≤ 30600, the lists of
  bsd/MonskyCheck153, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero153F   s₂(n) = 0 for every n in zeroList
    sel_pos153F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck153F
open MonskyCheck MonskyFast

def zeroList : List Nat := [30401, 30403, 30417, 30418, 30426, 30427, 30441, 30442, 30457, 30458, 30459, 30467, 30489, 30491, 30498, 30499, 30507, 30514, 30538, 30539, 30554, 30562, 30563, 30569, 30571, 30579, 30594]
def posList : List (Nat × Nat) := [(30405, 1), (30406, 1), (30407, 1), (30409, 2), (30410, 2), (30413, 3), (30414, 1), (30415, 1), (30419, 2), (30421, 3), (30422, 1), (30423, 1), (30430, 1), (30431, 1), (30433, 2), (30434, 2), (30435, 2), (30437, 1), (30439, 1), (30443, 2), (30445, 3), (30446, 1), (30449, 2), (30451, 2), (30453, 1), (30454, 1), (30455, 1), (30461, 1), (30462, 1), (30463, 3), (30466, 2), (30469, 1), (30470, 1), (30471, 1), (30473, 2), (30477, 1), (30479, 1), (30481, 2), (30482, 2), (30485, 1), (30486, 1), (30487, 1), (30490, 2), (30493, 1), (30494, 1), (30495, 1), (30497, 2), (30502, 1), (30503, 1), (30505, 2), (30506, 2), (30509, 1), (30511, 1), (30513, 2), (30515, 2), (30517, 1), (30518, 1), (30521, 2), (30522, 2), (30523, 2), (30526, 1), (30529, 2), (30530, 2), (30531, 2), (30533, 1), (30534, 1), (30535, 1), (30541, 1), (30542, 1), (30543, 1), (30545, 2), (30547, 2), (30549, 1), (30551, 1), (30553, 2), (30557, 1), (30558, 1), (30559, 1), (30561, 2), (30565, 1), (30566, 1), (30567, 1), (30570, 2), (30574, 1), (30577, 2), (30578, 2), (30581, 3), (30583, 1), (30585, 2), (30586, 2), (30587, 2), (30590, 1), (30593, 2), (30595, 2), (30597, 1), (30598, 1), (30599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero153F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos153F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck153F

#print axioms MonskyCheck153F.sel_zero153F
#print axioms MonskyCheck153F.sel_pos153F
