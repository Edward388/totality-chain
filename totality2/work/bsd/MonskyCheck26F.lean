/-
  bsd/MonskyCheck26F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 5001 ≤ n ≤ 5200, the lists of
  bsd/MonskyCheck26, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero26F   s₂(n) = 0 for every n in zeroList
    sel_pos26F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck26F
open MonskyCheck MonskyFast

def zeroList : List Nat := [5001, 5003, 5010, 5011, 5018, 5019, 5027, 5035, 5051, 5059, 5074, 5090, 5091, 5097, 5098, 5099, 5106, 5107, 5114, 5122, 5123, 5131, 5137, 5146, 5147, 5154, 5162, 5163, 5169, 5171, 5179, 5187]
def posList : List (Nat × Nat) := [(5002, 2), (5005, 1), (5006, 1), (5007, 1), (5009, 2), (5014, 1), (5015, 1), (5017, 2), (5021, 1), (5023, 1), (5026, 2), (5029, 1), (5030, 1), (5033, 2), (5034, 2), (5037, 3), (5038, 1), (5039, 1), (5042, 2), (5045, 3), (5053, 1), (5055, 1), (5057, 2), (5061, 1), (5062, 1), (5063, 1), (5065, 2), (5066, 2), (5069, 3), (5071, 1), (5073, 2), (5077, 1), (5078, 1), (5079, 1), (5081, 2), (5083, 2), (5086, 1), (5087, 1), (5089, 2), (5093, 1), (5095, 1), (5101, 1), (5102, 1), (5105, 2), (5109, 1), (5110, 1), (5111, 1), (5113, 2), (5115, 2), (5117, 1), (5118, 1), (5119, 1), (5126, 1), (5127, 1), (5129, 2), (5133, 1), (5134, 3), (5135, 3), (5138, 2), (5141, 3), (5142, 1), (5143, 1), (5149, 1), (5151, 1), (5153, 2), (5155, 2), (5158, 1), (5159, 1), (5161, 2), (5165, 1), (5167, 1), (5170, 2), (5173, 1), (5174, 1), (5177, 2), (5178, 2), (5181, 1), (5182, 1), (5183, 3), (5185, 2), (5186, 2), (5189, 1), (5190, 1), (5191, 1), (5195, 2), (5197, 1), (5198, 1), (5199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero26F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos26F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck26F

#print axioms MonskyCheck26F.sel_zero26F
#print axioms MonskyCheck26F.sel_pos26F
