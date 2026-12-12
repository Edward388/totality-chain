/-
  bsd/MonskyCheck38F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 7401 ≤ n ≤ 7600, the lists of
  bsd/MonskyCheck38, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero38F   s₂(n) = 0 for every n in zeroList
    sel_pos38F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck38F
open MonskyCheck MonskyFast

def zeroList : List Nat := [7401, 7402, 7403, 7411, 7418, 7435, 7451, 7458, 7459, 7466, 7474, 7482, 7483, 7490, 7491, 7499, 7507, 7513, 7521, 7523, 7539, 7545, 7547, 7553, 7554, 7562, 7570, 7571, 7593, 7594]
def posList : List (Nat × Nat) := [(7405, 3), (7409, 2), (7410, 2), (7413, 1), (7414, 1), (7415, 1), (7417, 2), (7419, 2), (7421, 1), (7422, 1), (7423, 1), (7426, 2), (7427, 2), (7429, 1), (7430, 1), (7431, 1), (7433, 2), (7437, 1), (7438, 1), (7439, 1), (7441, 2), (7445, 3), (7446, 1), (7447, 1), (7449, 2), (7453, 3), (7454, 1), (7455, 1), (7457, 2), (7462, 1), (7463, 1), (7465, 2), (7467, 2), (7469, 1), (7471, 1), (7473, 2), (7477, 1), (7478, 1), (7481, 2), (7485, 1), (7486, 1), (7487, 1), (7489, 2), (7493, 1), (7494, 3), (7495, 1), (7498, 2), (7501, 1), (7503, 1), (7505, 2), (7509, 1), (7510, 1), (7511, 3), (7517, 1), (7518, 1), (7519, 1), (7522, 2), (7526, 1), (7527, 1), (7529, 2), (7530, 2), (7531, 2), (7534, 1), (7535, 1), (7537, 2), (7538, 2), (7541, 1), (7543, 1), (7549, 1), (7555, 2), (7557, 1), (7558, 1), (7559, 1), (7561, 2), (7563, 2), (7565, 3), (7566, 1), (7567, 1), (7573, 1), (7574, 1), (7577, 2), (7579, 2), (7582, 3), (7583, 1), (7585, 4), (7586, 2), (7589, 1), (7590, 1), (7591, 1), (7597, 1), (7598, 1), (7599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero38F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos38F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck38F

#print axioms MonskyCheck38F.sel_zero38F
#print axioms MonskyCheck38F.sel_pos38F
