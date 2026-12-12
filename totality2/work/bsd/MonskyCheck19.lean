/-
  bsd/MonskyCheck19.lean — T39 cycle 343 (goal G73): Monsky's 2-Selmer matrix for squarefree 3601 ≤ n ≤ 3800, by rfl.
  s₂(n) = 0 for 33 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 84 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck19
open MonskyCheck

def zeroList : List Nat := [3611, 3619, 3633, 3635, 3641, 3642, 3643, 3651, 3657, 3659, 3666, 3667, 3683, 3691, 3706, 3707, 3714, 3715, 3722, 3723, 3729, 3730, 3731, 3738, 3739, 3745, 3754, 3763, 3770, 3777, 3779, 3786, 3795]
def posList : List (Nat × Nat) := [(3601, 2), (3602, 2), (3603, 2), (3605, 1), (3606, 3), (3607, 1), (3613, 1), (3614, 1), (3615, 3), (3617, 2), (3621, 1), (3622, 1), (3623, 1), (3629, 1), (3631, 1), (3634, 2), (3637, 1), (3638, 1), (3639, 1), (3646, 1), (3647, 1), (3649, 2), (3653, 1), (3655, 1), (3658, 2), (3661, 1), (3662, 1), (3665, 2), (3669, 1), (3670, 1), (3671, 1), (3673, 2), (3674, 2), (3677, 1), (3678, 1), (3679, 1), (3682, 2), (3685, 1), (3686, 1), (3687, 1), (3689, 2), (3693, 1), (3694, 1), (3695, 1), (3697, 2), (3701, 1), (3702, 1), (3705, 2), (3709, 1), (3710, 1), (3711, 1), (3713, 2), (3719, 1), (3727, 1), (3733, 1), (3734, 1), (3737, 2), (3741, 1), (3742, 1), (3743, 1), (3746, 2), (3747, 2), (3749, 1), (3755, 2), (3758, 1), (3759, 1), (3761, 2), (3765, 1), (3766, 1), (3767, 1), (3769, 2), (3774, 1), (3778, 2), (3781, 1), (3782, 1), (3783, 1), (3785, 2), (3787, 2), (3790, 1), (3791, 3), (3793, 2), (3794, 2), (3797, 1), (3799, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero19 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos19 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck19

#print axioms MonskyCheck19.sel_zero19
#print axioms MonskyCheck19.sel_pos19
