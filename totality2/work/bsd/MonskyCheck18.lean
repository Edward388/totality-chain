/-
  bsd/MonskyCheck18.lean — T39 cycle 339 (goal G72): Monsky's 2-Selmer matrix for squarefree 3401 ≤ n ≤ 3600, by rfl.
  s₂(n) = 0 for 35 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 86 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck18
open MonskyCheck

def zeroList : List Nat := [3401, 3410, 3417, 3418, 3426, 3427, 3441, 3451, 3466, 3467, 3482, 3489, 3490, 3491, 3499, 3513, 3514, 3515, 3522, 3523, 3530, 3531, 3538, 3539, 3547, 3553, 3561, 3562, 3563, 3569, 3571, 3578, 3579, 3586, 3587]
def posList : List (Nat × Nat) := [(3403, 2), (3405, 1), (3406, 1), (3407, 1), (3409, 2), (3413, 1), (3414, 1), (3415, 1), (3419, 2), (3421, 1), (3422, 1), (3423, 1), (3431, 1), (3433, 2), (3434, 2), (3435, 2), (3437, 1), (3439, 1), (3442, 2), (3443, 2), (3445, 1), (3446, 1), (3449, 2), (3453, 1), (3454, 1), (3455, 1), (3457, 2), (3458, 2), (3459, 2), (3461, 1), (3462, 3), (3463, 1), (3469, 1), (3470, 1), (3471, 1), (3473, 2), (3477, 1), (3478, 1), (3485, 1), (3486, 1), (3487, 1), (3493, 1), (3494, 1), (3495, 1), (3497, 2), (3498, 2), (3502, 3), (3503, 3), (3505, 2), (3506, 2), (3507, 2), (3511, 1), (3517, 1), (3518, 1), (3521, 2), (3526, 3), (3527, 1), (3529, 2), (3533, 1), (3534, 1), (3535, 1), (3541, 1), (3542, 1), (3543, 1), (3545, 2), (3551, 1), (3554, 2), (3557, 1), (3558, 1), (3559, 1), (3565, 1), (3566, 1), (3567, 1), (3570, 2), (3574, 1), (3581, 1), (3583, 1), (3585, 2), (3589, 1), (3590, 1), (3593, 2), (3594, 2), (3595, 2), (3597, 1), (3598, 1), (3599, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero18 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos18 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck18

#print axioms MonskyCheck18.sel_zero18
#print axioms MonskyCheck18.sel_pos18
