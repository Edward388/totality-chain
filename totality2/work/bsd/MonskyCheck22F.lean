/-
  bsd/MonskyCheck22F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 4201 ≤ n ≤ 4400, the lists of
  bsd/MonskyCheck22, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero22F   s₂(n) = 0 for every n in zeroList
    sel_pos22F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck22F
open MonskyCheck MonskyFast

def zeroList : List Nat := [4202, 4209, 4210, 4211, 4219, 4227, 4233, 4234, 4243, 4259, 4281, 4282, 4283, 4298, 4299, 4307, 4313, 4315, 4323, 4330, 4331, 4339, 4346, 4353, 4355, 4362, 4363, 4371, 4377, 4378, 4386, 4395]
def posList : List (Nat × Nat) := [(4201, 2), (4206, 1), (4207, 1), (4213, 1), (4215, 1), (4217, 2), (4218, 2), (4222, 1), (4223, 3), (4226, 2), (4229, 1), (4231, 1), (4237, 1), (4238, 1), (4241, 2), (4242, 2), (4245, 1), (4246, 1), (4247, 1), (4249, 2), (4251, 2), (4253, 1), (4254, 1), (4255, 1), (4258, 2), (4261, 1), (4262, 1), (4265, 2), (4267, 2), (4269, 1), (4270, 1), (4271, 1), (4273, 2), (4274, 2), (4277, 1), (4278, 1), (4279, 1), (4285, 1), (4286, 1), (4287, 1), (4289, 2), (4290, 2), (4291, 2), (4294, 1), (4295, 1), (4297, 2), (4301, 1), (4303, 1), (4305, 2), (4306, 2), (4309, 1), (4310, 1), (4314, 2), (4317, 1), (4318, 3), (4319, 3), (4321, 2), (4322, 2), (4326, 1), (4327, 1), (4333, 1), (4334, 1), (4337, 2), (4341, 1), (4342, 1), (4343, 1), (4345, 2), (4349, 1), (4351, 1), (4354, 2), (4357, 1), (4358, 1), (4359, 1), (4366, 1), (4367, 1), (4369, 4), (4370, 2), (4373, 1), (4379, 2), (4381, 3), (4382, 1), (4385, 2), (4387, 2), (4389, 1), (4390, 1), (4391, 1), (4393, 2), (4397, 1), (4398, 1), (4399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero22F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos22F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck22F

#print axioms MonskyCheck22F.sel_zero22F
#print axioms MonskyCheck22F.sel_pos22F
