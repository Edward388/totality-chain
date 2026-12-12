/-
  bsd/MonskyCheck27F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 5201 ≤ n ≤ 5400, the lists of
  bsd/MonskyCheck27, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero27F   s₂(n) = 0 for every n in zeroList
    sel_pos27F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck27F
open MonskyCheck MonskyFast

def zeroList : List Nat := [5227, 5241, 5242, 5251, 5267, 5282, 5289, 5291, 5298, 5307, 5313, 5315, 5323, 5330, 5339, 5347, 5354, 5361, 5369, 5377, 5379, 5386, 5387, 5395]
def posList : List (Nat × Nat) := [(5201, 2), (5205, 1), (5206, 3), (5207, 3), (5209, 2), (5210, 2), (5213, 1), (5214, 1), (5215, 1), (5217, 2), (5218, 2), (5219, 2), (5221, 1), (5222, 1), (5223, 1), (5226, 2), (5230, 1), (5231, 1), (5233, 2), (5234, 2), (5235, 2), (5237, 1), (5245, 3), (5246, 1), (5249, 2), (5253, 1), (5254, 1), (5255, 1), (5257, 2), (5258, 2), (5259, 2), (5261, 1), (5262, 1), (5263, 1), (5266, 2), (5269, 1), (5270, 1), (5271, 1), (5273, 2), (5277, 1), (5278, 1), (5279, 1), (5281, 2), (5285, 1), (5286, 1), (5287, 1), (5293, 1), (5294, 1), (5295, 1), (5297, 2), (5299, 2), (5302, 1), (5303, 1), (5305, 2), (5306, 2), (5309, 1), (5311, 1), (5314, 2), (5317, 1), (5318, 1), (5321, 2), (5322, 2), (5326, 1), (5327, 1), (5331, 2), (5333, 1), (5334, 1), (5335, 1), (5338, 2), (5342, 1), (5343, 1), (5345, 2), (5349, 1), (5351, 1), (5353, 2), (5357, 1), (5358, 1), (5359, 3), (5362, 2), (5363, 2), (5365, 1), (5366, 1), (5367, 1), (5370, 2), (5371, 2), (5374, 1), (5378, 2), (5381, 1), (5383, 1), (5385, 2), (5389, 1), (5393, 2), (5394, 2), (5397, 1), (5398, 1), (5399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero27F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos27F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck27F

#print axioms MonskyCheck27F.sel_zero27F
#print axioms MonskyCheck27F.sel_pos27F
