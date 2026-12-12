/-
  bsd/MonskyCheck19F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 3601 ≤ n ≤ 3800, the lists of
  bsd/MonskyCheck19, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero19F   s₂(n) = 0 for every n in zeroList
    sel_pos19F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck19F
open MonskyCheck MonskyFast

def zeroList : List Nat := [3611, 3619, 3633, 3635, 3641, 3642, 3643, 3651, 3657, 3659, 3666, 3667, 3683, 3691, 3706, 3707, 3714, 3715, 3722, 3723, 3729, 3730, 3731, 3738, 3739, 3745, 3754, 3763, 3770, 3777, 3779, 3786, 3795]
def posList : List (Nat × Nat) := [(3601, 2), (3602, 2), (3603, 2), (3605, 1), (3606, 3), (3607, 1), (3613, 1), (3614, 1), (3615, 3), (3617, 2), (3621, 1), (3622, 1), (3623, 1), (3629, 1), (3631, 1), (3634, 2), (3637, 1), (3638, 1), (3639, 1), (3646, 1), (3647, 1), (3649, 2), (3653, 1), (3655, 1), (3658, 2), (3661, 1), (3662, 1), (3665, 2), (3669, 1), (3670, 1), (3671, 1), (3673, 2), (3674, 2), (3677, 1), (3678, 1), (3679, 1), (3682, 2), (3685, 1), (3686, 1), (3687, 1), (3689, 2), (3693, 1), (3694, 1), (3695, 1), (3697, 2), (3701, 1), (3702, 1), (3705, 2), (3709, 1), (3710, 1), (3711, 1), (3713, 2), (3719, 1), (3727, 1), (3733, 1), (3734, 1), (3737, 2), (3741, 1), (3742, 1), (3743, 1), (3746, 2), (3747, 2), (3749, 1), (3755, 2), (3758, 1), (3759, 1), (3761, 2), (3765, 1), (3766, 1), (3767, 1), (3769, 2), (3774, 1), (3778, 2), (3781, 1), (3782, 1), (3783, 1), (3785, 2), (3787, 2), (3790, 1), (3791, 3), (3793, 2), (3794, 2), (3797, 1), (3799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero19F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos19F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck19F

#print axioms MonskyCheck19F.sel_zero19F
#print axioms MonskyCheck19F.sel_pos19F
