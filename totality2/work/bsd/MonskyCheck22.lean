/-
  bsd/MonskyCheck22.lean — T39 cycle 346 (goal G76): Monsky's 2-Selmer matrix for squarefree 4201 ≤ n ≤ 4400, by rfl.
  s₂(n) = 0 for 32 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 90 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck22
open MonskyCheck

def zeroList : List Nat := [4202, 4209, 4210, 4211, 4219, 4227, 4233, 4234, 4243, 4259, 4281, 4282, 4283, 4298, 4299, 4307, 4313, 4315, 4323, 4330, 4331, 4339, 4346, 4353, 4355, 4362, 4363, 4371, 4377, 4378, 4386, 4395]
def posList : List (Nat × Nat) := [(4201, 2), (4206, 1), (4207, 1), (4213, 1), (4215, 1), (4217, 2), (4218, 2), (4222, 1), (4223, 3), (4226, 2), (4229, 1), (4231, 1), (4237, 1), (4238, 1), (4241, 2), (4242, 2), (4245, 1), (4246, 1), (4247, 1), (4249, 2), (4251, 2), (4253, 1), (4254, 1), (4255, 1), (4258, 2), (4261, 1), (4262, 1), (4265, 2), (4267, 2), (4269, 1), (4270, 1), (4271, 1), (4273, 2), (4274, 2), (4277, 1), (4278, 1), (4279, 1), (4285, 1), (4286, 1), (4287, 1), (4289, 2), (4290, 2), (4291, 2), (4294, 1), (4295, 1), (4297, 2), (4301, 1), (4303, 1), (4305, 2), (4306, 2), (4309, 1), (4310, 1), (4314, 2), (4317, 1), (4318, 3), (4319, 3), (4321, 2), (4322, 2), (4326, 1), (4327, 1), (4333, 1), (4334, 1), (4337, 2), (4341, 1), (4342, 1), (4343, 1), (4345, 2), (4349, 1), (4351, 1), (4354, 2), (4357, 1), (4358, 1), (4359, 1), (4366, 1), (4367, 1), (4369, 4), (4370, 2), (4373, 1), (4379, 2), (4381, 3), (4382, 1), (4385, 2), (4387, 2), (4389, 1), (4390, 1), (4391, 1), (4393, 2), (4397, 1), (4398, 1), (4399, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero22 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos22 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck22

#print axioms MonskyCheck22.sel_zero22
#print axioms MonskyCheck22.sel_pos22
