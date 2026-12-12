/-
  bsd/MonskyCheck25F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 4801 ≤ n ≤ 5000, the lists of
  bsd/MonskyCheck25, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero25F   s₂(n) = 0 for every n in zeroList
    sel_pos25F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck25F
open MonskyCheck MonskyFast

def zeroList : List Nat := [4803, 4809, 4811, 4818, 4819, 4835, 4857, 4859, 4865, 4866, 4873, 4874, 4881, 4883, 4890, 4897, 4906, 4915, 4922, 4929, 4931, 4938, 4945, 4947, 4954, 4962, 4970, 4978, 4979, 4987, 4994]
def posList : List (Nat × Nat) := [(4801, 2), (4807, 1), (4810, 2), (4813, 1), (4814, 1), (4817, 2), (4821, 1), (4822, 1), (4823, 1), (4826, 2), (4827, 2), (4829, 1), (4830, 1), (4831, 1), (4834, 2), (4837, 1), (4838, 3), (4839, 1), (4841, 2), (4843, 2), (4845, 1), (4846, 1), (4847, 1), (4849, 2), (4853, 1), (4854, 1), (4855, 1), (4858, 2), (4861, 1), (4862, 1), (4863, 1), (4867, 2), (4870, 1), (4871, 1), (4877, 1), (4879, 1), (4882, 2), (4885, 1), (4886, 1), (4889, 2), (4891, 2), (4893, 1), (4894, 1), (4895, 3), (4898, 2), (4899, 2), (4902, 1), (4903, 1), (4907, 2), (4909, 1), (4910, 1), (4911, 1), (4917, 1), (4918, 1), (4919, 1), (4921, 2), (4926, 1), (4927, 1), (4930, 2), (4933, 1), (4934, 1), (4935, 1), (4937, 2), (4939, 2), (4942, 1), (4943, 1), (4946, 2), (4951, 1), (4953, 2), (4955, 2), (4957, 1), (4958, 1), (4963, 2), (4965, 1), (4966, 1), (4967, 1), (4969, 2), (4971, 2), (4973, 1), (4974, 1), (4981, 3), (4982, 1), (4983, 1), (4985, 2), (4989, 1), (4990, 1), (4991, 1), (4993, 2), (4997, 1), (4999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero25F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos25F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck25F

#print axioms MonskyCheck25F.sel_zero25F
#print axioms MonskyCheck25F.sel_pos25F
