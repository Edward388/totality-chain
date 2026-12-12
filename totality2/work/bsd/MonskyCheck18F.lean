/-
  bsd/MonskyCheck18F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 3401 ≤ n ≤ 3600, the lists of
  bsd/MonskyCheck18, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero18F   s₂(n) = 0 for every n in zeroList
    sel_pos18F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck18F
open MonskyCheck MonskyFast

def zeroList : List Nat := [3401, 3410, 3417, 3418, 3426, 3427, 3441, 3451, 3466, 3467, 3482, 3489, 3490, 3491, 3499, 3513, 3514, 3515, 3522, 3523, 3530, 3531, 3538, 3539, 3547, 3553, 3561, 3562, 3563, 3569, 3571, 3578, 3579, 3586, 3587]
def posList : List (Nat × Nat) := [(3403, 2), (3405, 1), (3406, 1), (3407, 1), (3409, 2), (3413, 1), (3414, 1), (3415, 1), (3419, 2), (3421, 1), (3422, 1), (3423, 1), (3431, 1), (3433, 2), (3434, 2), (3435, 2), (3437, 1), (3439, 1), (3442, 2), (3443, 2), (3445, 1), (3446, 1), (3449, 2), (3453, 1), (3454, 1), (3455, 1), (3457, 2), (3458, 2), (3459, 2), (3461, 1), (3462, 3), (3463, 1), (3469, 1), (3470, 1), (3471, 1), (3473, 2), (3477, 1), (3478, 1), (3485, 1), (3486, 1), (3487, 1), (3493, 1), (3494, 1), (3495, 1), (3497, 2), (3498, 2), (3502, 3), (3503, 3), (3505, 2), (3506, 2), (3507, 2), (3511, 1), (3517, 1), (3518, 1), (3521, 2), (3526, 3), (3527, 1), (3529, 2), (3533, 1), (3534, 1), (3535, 1), (3541, 1), (3542, 1), (3543, 1), (3545, 2), (3551, 1), (3554, 2), (3557, 1), (3558, 1), (3559, 1), (3565, 1), (3566, 1), (3567, 1), (3570, 2), (3574, 1), (3581, 1), (3583, 1), (3585, 2), (3589, 1), (3590, 1), (3593, 2), (3594, 2), (3595, 2), (3597, 1), (3598, 1), (3599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero18F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos18F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck18F

#print axioms MonskyCheck18F.sel_zero18F
#print axioms MonskyCheck18F.sel_pos18F
