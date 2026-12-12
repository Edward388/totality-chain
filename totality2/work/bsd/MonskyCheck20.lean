/-
  bsd/MonskyCheck20.lean — T39 cycle 344 (goal G74): Monsky's 2-Selmer matrix for squarefree 3801 ≤ n ≤ 4000, by rfl.
  s₂(n) = 0 for 36 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 88 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck20
open MonskyCheck

def zeroList : List Nat := [3801, 3802, 3803, 3811, 3817, 3818, 3819, 3827, 3835, 3849, 3851, 3858, 3859, 3866, 3867, 3873, 3874, 3890, 3898, 3907, 3913, 3921, 3922, 3923, 3931, 3938, 3945, 3946, 3947, 3953, 3954, 3955, 3962, 3970, 3994, 3995]
def posList : List (Nat × Nat) := [(3805, 3), (3806, 1), (3809, 2), (3810, 2), (3813, 1), (3814, 1), (3815, 1), (3821, 1), (3823, 1), (3826, 2), (3829, 1), (3830, 1), (3831, 1), (3833, 2), (3837, 1), (3838, 1), (3839, 1), (3841, 2), (3842, 2), (3845, 3), (3846, 1), (3847, 1), (3853, 1), (3854, 1), (3855, 1), (3857, 2), (3862, 1), (3863, 1), (3865, 2), (3869, 1), (3877, 1), (3878, 1), (3881, 2), (3882, 2), (3883, 2), (3885, 1), (3886, 1), (3889, 2), (3891, 2), (3893, 3), (3894, 1), (3895, 1), (3899, 2), (3901, 1), (3902, 1), (3903, 1), (3905, 2), (3909, 1), (3910, 1), (3911, 1), (3914, 2), (3917, 1), (3918, 1), (3919, 1), (3926, 1), (3927, 1), (3929, 2), (3930, 2), (3934, 3), (3935, 1), (3937, 2), (3939, 2), (3941, 1), (3943, 1), (3949, 1), (3957, 1), (3958, 1), (3959, 1), (3961, 2), (3963, 2), (3965, 3), (3966, 1), (3967, 1), (3973, 1), (3974, 1), (3977, 2), (3979, 2), (3981, 1), (3982, 1), (3983, 3), (3985, 2), (3986, 2), (3989, 1), (3990, 1), (3991, 1), (3997, 1), (3998, 1), (3999, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero20 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos20 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck20

#print axioms MonskyCheck20.sel_zero20
#print axioms MonskyCheck20.sel_pos20
