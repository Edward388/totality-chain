/-
  bsd/MonskyCheck21F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 4001 ≤ n ≤ 4200, the lists of
  bsd/MonskyCheck21, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero21F   s₂(n) = 0 for every n in zeroList
    sel_pos21F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck21F
open MonskyCheck MonskyFast

def zeroList : List Nat := [4003, 4009, 4011, 4019, 4026, 4027, 4035, 4042, 4051, 4058, 4066, 4074, 4082, 4083, 4089, 4091, 4098, 4099, 4106, 4115, 4138, 4139, 4146, 4147, 4155, 4163, 4169, 4170, 4186, 4187]
def posList : List (Nat × Nat) := [(4001, 2), (4002, 2), (4006, 1), (4007, 1), (4010, 2), (4013, 1), (4015, 1), (4017, 2), (4021, 1), (4022, 1), (4029, 1), (4030, 1), (4031, 1), (4033, 2), (4034, 2), (4037, 1), (4038, 3), (4039, 1), (4043, 2), (4045, 3), (4047, 1), (4049, 2), (4053, 3), (4054, 1), (4055, 1), (4057, 2), (4061, 1), (4062, 1), (4063, 3), (4065, 2), (4069, 3), (4070, 1), (4071, 1), (4073, 2), (4078, 1), (4079, 1), (4081, 2), (4085, 1), (4087, 1), (4090, 2), (4093, 1), (4094, 1), (4097, 2), (4101, 1), (4102, 1), (4103, 1), (4105, 2), (4109, 1), (4110, 1), (4111, 1), (4117, 1), (4118, 1), (4119, 1), (4121, 2), (4123, 2), (4126, 1), (4127, 1), (4129, 2), (4130, 2), (4133, 1), (4134, 1), (4135, 1), (4137, 2), (4141, 1), (4142, 1), (4143, 1), (4145, 2), (4151, 1), (4153, 2), (4154, 2), (4157, 1), (4159, 1), (4161, 2), (4162, 2), (4166, 1), (4171, 2), (4173, 1), (4174, 1), (4177, 2), (4178, 2), (4179, 2), (4181, 1), (4182, 1), (4183, 3), (4189, 1), (4190, 1), (4191, 1), (4193, 2), (4195, 2), (4197, 1), (4198, 1), (4199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero21F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos21F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck21F

#print axioms MonskyCheck21F.sel_zero21F
#print axioms MonskyCheck21F.sel_pos21F
