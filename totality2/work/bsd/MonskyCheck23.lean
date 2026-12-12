/-
  bsd/MonskyCheck23.lean — T39 cycle 347 (goal G77): Monsky's 2-Selmer matrix for squarefree 4401 ≤ n ≤ 4600, by rfl.
  s₂(n) = 0 for 33 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 87 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck23
open MonskyCheck

def zeroList : List Nat := [4403, 4426, 4433, 4434, 4435, 4442, 4443, 4449, 4451, 4465, 4474, 4483, 4497, 4498, 4499, 4506, 4507, 4514, 4515, 4521, 4522, 4523, 4530, 4538, 4539, 4547, 4569, 4570, 4578, 4579, 4585, 4586, 4593]
def posList : List (Nat × Nat) := [(4402, 2), (4405, 3), (4406, 1), (4407, 1), (4409, 2), (4411, 2), (4413, 1), (4414, 1), (4415, 1), (4417, 2), (4421, 1), (4422, 1), (4423, 1), (4427, 2), (4429, 1), (4430, 1), (4431, 1), (4438, 1), (4439, 3), (4441, 2), (4445, 1), (4447, 1), (4453, 3), (4454, 1), (4457, 2), (4458, 2), (4461, 1), (4462, 1), (4463, 1), (4466, 2), (4467, 2), (4469, 1), (4470, 1), (4471, 3), (4478, 1), (4479, 1), (4481, 2), (4485, 1), (4486, 1), (4487, 3), (4490, 2), (4493, 1), (4494, 1), (4495, 1), (4501, 1), (4502, 1), (4503, 1), (4505, 2), (4510, 1), (4511, 1), (4513, 2), (4517, 1), (4519, 1), (4526, 1), (4529, 2), (4531, 2), (4533, 1), (4534, 1), (4535, 1), (4537, 2), (4541, 1), (4542, 1), (4543, 1), (4546, 2), (4549, 1), (4551, 1), (4553, 2), (4555, 2), (4558, 1), (4559, 3), (4561, 2), (4562, 2), (4565, 1), (4566, 1), (4567, 1), (4571, 2), (4573, 1), (4574, 1), (4577, 2), (4582, 1), (4583, 1), (4587, 2), (4589, 1), (4591, 1), (4594, 2), (4595, 2), (4597, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero23 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos23 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck23

#print axioms MonskyCheck23.sel_zero23
#print axioms MonskyCheck23.sel_pos23
