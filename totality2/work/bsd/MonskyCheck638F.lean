/-
  bsd/MonskyCheck638F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 127401 ≤ n ≤ 127600, the lists of
  bsd/MonskyCheck638, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero638F   s₂(n) = 0 for every n in zeroList
    sel_pos638F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck638F
open MonskyCheck MonskyFast

def zeroList : List Nat := [127401, 127402, 127403, 127409, 127410, 127418, 127419, 127427, 127434, 127435, 127457, 127459, 127466, 127473, 127482, 127491, 127497, 127499, 127505, 127506, 127507, 127515, 127523, 127531, 127538, 127545, 127546, 127555, 127562, 127569, 127570, 127578, 127579, 127585, 127594]
def posList : List (Nat × Nat) := [(127405, 1), (127406, 1), (127407, 1), (127411, 2), (127414, 1), (127415, 1), (127417, 2), (127421, 1), (127423, 1), (127429, 3), (127430, 1), (127437, 1), (127438, 1), (127439, 1), (127441, 2), (127442, 2), (127443, 2), (127445, 3), (127446, 1), (127447, 1), (127451, 2), (127453, 1), (127454, 1), (127455, 3), (127461, 1), (127462, 1), (127463, 1), (127465, 2), (127469, 1), (127470, 1), (127471, 1), (127474, 2), (127477, 1), (127478, 1), (127479, 1), (127481, 2), (127483, 2), (127486, 1), (127487, 1), (127490, 2), (127493, 1), (127495, 1), (127501, 1), (127502, 1), (127509, 1), (127510, 1), (127511, 3), (127513, 2), (127514, 2), (127517, 3), (127518, 1), (127519, 1), (127522, 2), (127526, 1), (127527, 1), (127529, 2), (127533, 3), (127535, 1), (127537, 4), (127541, 1), (127542, 1), (127543, 1), (127549, 1), (127551, 1), (127553, 2), (127554, 2), (127558, 3), (127559, 1), (127561, 2), (127563, 2), (127565, 1), (127567, 1), (127571, 2), (127573, 1), (127574, 1), (127577, 4), (127582, 1), (127583, 1), (127586, 2), (127587, 2), (127589, 1), (127590, 1), (127591, 1), (127597, 1), (127598, 1), (127599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero638F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos638F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck638F

#print axioms MonskyCheck638F.sel_zero638F
#print axioms MonskyCheck638F.sel_pos638F
