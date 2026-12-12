/-
  bsd/MonskyCheck53F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 10401 ≤ n ≤ 10600, the lists of
  bsd/MonskyCheck53, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero53F   s₂(n) = 0 for every n in zeroList
    sel_pos53F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck53F
open MonskyCheck MonskyFast

def zeroList : List Nat := [10401, 10403, 10410, 10411, 10417, 10426, 10427, 10435, 10442, 10459, 10465, 10473, 10474, 10482, 10483, 10497, 10498, 10499, 10506, 10507, 10515, 10522, 10523, 10531, 10554, 10561, 10569, 10570, 10578, 10579, 10595]
def posList : List (Nat × Nat) := [(10402, 2), (10405, 3), (10407, 1), (10409, 2), (10414, 3), (10415, 1), (10418, 2), (10419, 2), (10421, 3), (10423, 1), (10429, 1), (10430, 1), (10433, 2), (10434, 2), (10438, 3), (10439, 1), (10441, 2), (10445, 3), (10446, 1), (10447, 1), (10451, 2), (10453, 1), (10454, 1), (10455, 1), (10457, 2), (10461, 1), (10462, 1), (10463, 1), (10466, 2), (10470, 1), (10471, 1), (10477, 1), (10479, 1), (10481, 2), (10487, 1), (10489, 2), (10490, 2), (10491, 2), (10493, 1), (10495, 1), (10501, 1), (10502, 1), (10505, 2), (10509, 1), (10510, 1), (10511, 1), (10513, 2), (10514, 2), (10517, 3), (10518, 3), (10519, 1), (10526, 1), (10529, 2), (10533, 1), (10534, 1), (10537, 2), (10538, 2), (10541, 1), (10542, 1), (10543, 1), (10545, 2), (10546, 2), (10547, 2), (10549, 3), (10551, 1), (10553, 2), (10555, 2), (10558, 1), (10559, 1), (10562, 2), (10563, 2), (10565, 1), (10567, 1), (10573, 3), (10574, 1), (10577, 2), (10581, 1), (10582, 1), (10583, 1), (10585, 2), (10586, 2), (10587, 2), (10589, 1), (10590, 1), (10591, 1), (10594, 2), (10597, 1), (10598, 1), (10599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero53F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos53F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck53F

#print axioms MonskyCheck53F.sel_zero53F
#print axioms MonskyCheck53F.sel_pos53F
