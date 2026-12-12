/-
  bsd/MonskyCheck67F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 13201 ≤ n ≤ 13400, the lists of
  bsd/MonskyCheck67, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero67F   s₂(n) = 0 for every n in zeroList
    sel_pos67F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck67F
open MonskyCheck MonskyFast

def zeroList : List Nat := [13201, 13209, 13211, 13218, 13219, 13227, 13233, 13234, 13235, 13243, 13259, 13265, 13267, 13274, 13281, 13282, 13290, 13291, 13298, 13305, 13306, 13314, 13315, 13321, 13322, 13330, 13331, 13339, 13353, 13370, 13371, 13379, 13387, 13393, 13394]
def posList : List (Nat × Nat) := [(13202, 2), (13205, 1), (13206, 1), (13207, 1), (13210, 2), (13213, 3), (13214, 1), (13215, 1), (13217, 2), (13222, 1), (13223, 1), (13226, 2), (13229, 1), (13231, 1), (13237, 1), (13238, 1), (13241, 2), (13242, 2), (13245, 1), (13246, 1), (13247, 1), (13249, 2), (13251, 2), (13253, 3), (13255, 1), (13258, 2), (13261, 1), (13262, 1), (13263, 1), (13269, 1), (13270, 1), (13271, 3), (13273, 2), (13277, 1), (13278, 1), (13283, 2), (13285, 1), (13286, 1), (13287, 1), (13289, 2), (13295, 1), (13297, 2), (13299, 2), (13301, 1), (13303, 1), (13307, 2), (13309, 1), (13313, 2), (13317, 3), (13318, 1), (13319, 1), (13323, 2), (13326, 1), (13327, 1), (13333, 1), (13334, 1), (13335, 1), (13337, 2), (13341, 1), (13342, 3), (13343, 1), (13345, 2), (13346, 2), (13349, 1), (13354, 2), (13355, 2), (13358, 1), (13359, 3), (13361, 2), (13362, 2), (13363, 2), (13366, 3), (13367, 1), (13369, 2), (13373, 1), (13378, 2), (13381, 1), (13382, 1), (13385, 2), (13386, 2), (13389, 1), (13390, 1), (13391, 3), (13395, 2), (13397, 1), (13398, 1), (13399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero67F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos67F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck67F

#print axioms MonskyCheck67F.sel_zero67F
#print axioms MonskyCheck67F.sel_pos67F
