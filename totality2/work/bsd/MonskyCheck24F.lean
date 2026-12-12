/-
  bsd/MonskyCheck24F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 4601 ≤ n ≤ 4800, the lists of
  bsd/MonskyCheck24, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero24F   s₂(n) = 0 for every n in zeroList
    sel_pos24F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck24F
open MonskyCheck MonskyFast

def zeroList : List Nat := [4601, 4602, 4603, 4609, 4610, 4611, 4618, 4627, 4642, 4643, 4651, 4659, 4666, 4667, 4682, 4690, 4691, 4697, 4706, 4713, 4714, 4722, 4723, 4730, 4737, 4739, 4746, 4755, 4762, 4769, 4778, 4785, 4787, 4795]
def posList : List (Nat × Nat) := [(4605, 1), (4607, 3), (4613, 1), (4614, 3), (4615, 1), (4619, 2), (4621, 1), (4622, 1), (4623, 1), (4629, 1), (4630, 1), (4631, 1), (4633, 4), (4634, 2), (4637, 1), (4638, 1), (4639, 1), (4641, 2), (4645, 3), (4646, 1), (4647, 1), (4649, 2), (4654, 1), (4657, 2), (4658, 4), (4661, 1), (4663, 1), (4665, 2), (4669, 3), (4670, 1), (4673, 2), (4674, 2), (4677, 1), (4678, 1), (4679, 1), (4681, 2), (4683, 2), (4685, 1), (4686, 1), (4687, 1), (4694, 1), (4695, 1), (4699, 2), (4701, 1), (4702, 1), (4703, 1), (4705, 2), (4709, 1), (4710, 1), (4711, 3), (4715, 2), (4717, 3), (4718, 3), (4721, 2), (4726, 1), (4727, 1), (4729, 2), (4731, 2), (4733, 1), (4735, 1), (4738, 2), (4741, 1), (4742, 1), (4745, 2), (4747, 2), (4749, 1), (4751, 1), (4754, 2), (4757, 1), (4758, 1), (4759, 1), (4763, 2), (4765, 1), (4766, 1), (4767, 1), (4771, 2), (4773, 1), (4774, 1), (4777, 4), (4781, 1), (4782, 1), (4783, 1), (4786, 2), (4789, 1), (4790, 1), (4791, 1), (4793, 2), (4794, 2), (4798, 1), (4799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero24F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos24F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck24F

#print axioms MonskyCheck24F.sel_zero24F
#print axioms MonskyCheck24F.sel_pos24F
