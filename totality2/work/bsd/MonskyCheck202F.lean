/-
  bsd/MonskyCheck202F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 40201 ≤ n ≤ 40400, the lists of
  bsd/MonskyCheck202, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero202F   s₂(n) = 0 for every n in zeroList
    sel_pos202F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck202F
open MonskyCheck MonskyFast

def zeroList : List Nat := [40202, 40210, 40211, 40217, 40218, 40219, 40227, 40233, 40234, 40235, 40242, 40249, 40259, 40274, 40282, 40283, 40290, 40291, 40297, 40298, 40305, 40313, 40315, 40331, 40346, 40353, 40355, 40371, 40377, 40378, 40379, 40387, 40395]
def posList : List (Nat × Nat) := [(40201, 2), (40205, 1), (40206, 1), (40207, 1), (40209, 2), (40213, 1), (40214, 1), (40215, 1), (40223, 1), (40226, 2), (40231, 1), (40237, 1), (40238, 1), (40241, 2), (40243, 2), (40245, 1), (40246, 1), (40247, 1), (40251, 2), (40253, 1), (40254, 1), (40255, 1), (40258, 2), (40261, 1), (40262, 3), (40263, 1), (40265, 2), (40267, 2), (40269, 1), (40270, 1), (40271, 1), (40273, 2), (40277, 1), (40279, 1), (40281, 2), (40285, 1), (40286, 1), (40287, 1), (40289, 2), (40294, 1), (40295, 1), (40299, 2), (40301, 1), (40303, 3), (40306, 2), (40307, 2), (40309, 3), (40310, 1), (40314, 2), (40317, 1), (40318, 1), (40319, 1), (40321, 2), (40322, 2), (40323, 2), (40326, 1), (40330, 2), (40333, 1), (40334, 1), (40335, 3), (40337, 2), (40339, 2), (40341, 1), (40342, 1), (40343, 1), (40345, 2), (40349, 3), (40351, 1), (40354, 2), (40357, 1), (40358, 1), (40359, 1), (40361, 2), (40363, 2), (40366, 1), (40367, 1), (40369, 2), (40370, 2), (40373, 1), (40381, 1), (40382, 1), (40385, 4), (40386, 2), (40389, 1), (40390, 1), (40393, 2), (40394, 2), (40397, 3), (40398, 1), (40399, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero202F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos202F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck202F

#print axioms MonskyCheck202F.sel_zero202F
#print axioms MonskyCheck202F.sel_pos202F
