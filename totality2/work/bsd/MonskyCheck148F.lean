/-
  bsd/MonskyCheck148F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 29401 ≤ n ≤ 29600, the lists of
  bsd/MonskyCheck148, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero148F   s₂(n) = 0 for every n in zeroList
    sel_pos148F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck148F
open MonskyCheck MonskyFast

def zeroList : List Nat := [29409, 29411, 29418, 29419, 29433, 29434, 29441, 29442, 29443, 29458, 29467, 29482, 29483, 29490, 29491, 29499, 29505, 29507, 29513, 29515, 29522, 29530, 29531, 29539, 29546, 29553, 29555, 29570, 29571, 29577, 29578, 29586, 29587, 29594, 29595]
def posList : List (Nat × Nat) := [(29401, 2), (29402, 2), (29405, 3), (29407, 3), (29410, 2), (29413, 1), (29414, 1), (29415, 1), (29417, 2), (29422, 1), (29423, 1), (29426, 2), (29427, 2), (29429, 1), (29431, 1), (29437, 1), (29438, 3), (29445, 1), (29446, 1), (29447, 1), (29451, 2), (29453, 1), (29454, 1), (29455, 1), (29459, 2), (29461, 3), (29462, 1), (29463, 1), (29465, 2), (29469, 1), (29470, 1), (29471, 1), (29473, 2), (29474, 2), (29477, 1), (29479, 1), (29481, 2), (29485, 1), (29486, 1), (29487, 1), (29489, 2), (29494, 1), (29495, 1), (29497, 2), (29501, 1), (29503, 1), (29506, 2), (29509, 1), (29510, 1), (29514, 2), (29517, 1), (29518, 1), (29519, 1), (29521, 2), (29523, 2), (29526, 1), (29527, 1), (29533, 1), (29534, 1), (29535, 1), (29537, 2), (29541, 1), (29542, 1), (29543, 1), (29545, 2), (29549, 1), (29551, 1), (29554, 2), (29557, 1), (29558, 1), (29559, 1), (29561, 2), (29562, 2), (29563, 2), (29566, 1), (29567, 1), (29569, 2), (29573, 1), (29579, 2), (29581, 1), (29582, 1), (29585, 2), (29589, 1), (29590, 1), (29591, 1), (29593, 2), (29597, 1), (29598, 1), (29599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero148F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos148F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck148F

#print axioms MonskyCheck148F.sel_zero148F
#print axioms MonskyCheck148F.sel_pos148F
