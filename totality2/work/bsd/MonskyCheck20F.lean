/-
  bsd/MonskyCheck20F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 3801 ≤ n ≤ 4000, the lists of
  bsd/MonskyCheck20, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero20F   s₂(n) = 0 for every n in zeroList
    sel_pos20F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck20F
open MonskyCheck MonskyFast

def zeroList : List Nat := [3801, 3802, 3803, 3811, 3817, 3818, 3819, 3827, 3835, 3849, 3851, 3858, 3859, 3866, 3867, 3873, 3874, 3890, 3898, 3907, 3913, 3921, 3922, 3923, 3931, 3938, 3945, 3946, 3947, 3953, 3954, 3955, 3962, 3970, 3994, 3995]
def posList : List (Nat × Nat) := [(3805, 3), (3806, 1), (3809, 2), (3810, 2), (3813, 1), (3814, 1), (3815, 1), (3821, 1), (3823, 1), (3826, 2), (3829, 1), (3830, 1), (3831, 1), (3833, 2), (3837, 1), (3838, 1), (3839, 1), (3841, 2), (3842, 2), (3845, 3), (3846, 1), (3847, 1), (3853, 1), (3854, 1), (3855, 1), (3857, 2), (3862, 1), (3863, 1), (3865, 2), (3869, 1), (3877, 1), (3878, 1), (3881, 2), (3882, 2), (3883, 2), (3885, 1), (3886, 1), (3889, 2), (3891, 2), (3893, 3), (3894, 1), (3895, 1), (3899, 2), (3901, 1), (3902, 1), (3903, 1), (3905, 2), (3909, 1), (3910, 1), (3911, 1), (3914, 2), (3917, 1), (3918, 1), (3919, 1), (3926, 1), (3927, 1), (3929, 2), (3930, 2), (3934, 3), (3935, 1), (3937, 2), (3939, 2), (3941, 1), (3943, 1), (3949, 1), (3957, 1), (3958, 1), (3959, 1), (3961, 2), (3963, 2), (3965, 3), (3966, 1), (3967, 1), (3973, 1), (3974, 1), (3977, 2), (3979, 2), (3981, 1), (3982, 1), (3983, 3), (3985, 2), (3986, 2), (3989, 1), (3990, 1), (3991, 1), (3997, 1), (3998, 1), (3999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero20F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos20F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck20F

#print axioms MonskyCheck20F.sel_zero20F
#print axioms MonskyCheck20F.sel_pos20F
