/-
  bsd/MonskyCheck102F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 20201 ≤ n ≤ 20400, the lists of
  bsd/MonskyCheck102, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero102F   s₂(n) = 0 for every n in zeroList
    sel_pos102F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck102F
open MonskyCheck MonskyFast

def zeroList : List Nat := [20202, 20211, 20217, 20219, 20226, 20227, 20234, 20242, 20265, 20266, 20273, 20274, 20282, 20283, 20289, 20290, 20291, 20298, 20299, 20323, 20330, 20337, 20346, 20347, 20361, 20362, 20370, 20371, 20387]
def posList : List (Nat × Nat) := [(20201, 2), (20203, 2), (20206, 1), (20209, 2), (20210, 2), (20213, 1), (20215, 3), (20218, 2), (20221, 1), (20222, 1), (20229, 1), (20231, 1), (20233, 2), (20235, 2), (20238, 1), (20239, 1), (20243, 2), (20245, 3), (20246, 1), (20247, 1), (20249, 2), (20251, 2), (20253, 1), (20254, 1), (20255, 1), (20257, 2), (20258, 2), (20261, 1), (20262, 3), (20263, 1), (20267, 2), (20269, 1), (20270, 1), (20271, 1), (20278, 1), (20279, 1), (20281, 2), (20285, 1), (20287, 1), (20293, 1), (20294, 1), (20297, 2), (20301, 1), (20302, 1), (20303, 3), (20305, 2), (20306, 2), (20307, 2), (20309, 1), (20310, 1), (20311, 1), (20314, 2), (20315, 2), (20317, 1), (20318, 1), (20319, 1), (20321, 2), (20326, 1), (20327, 1), (20329, 2), (20333, 1), (20334, 1), (20338, 2), (20341, 1), (20342, 1), (20343, 1), (20345, 2), (20351, 1), (20353, 2), (20354, 2), (20355, 2), (20357, 1), (20359, 1), (20363, 2), (20365, 1), (20366, 3), (20369, 2), (20373, 1), (20374, 1), (20377, 2), (20378, 2), (20379, 2), (20381, 1), (20382, 1), (20383, 1), (20386, 2), (20389, 1), (20390, 1), (20391, 1), (20393, 2), (20395, 2), (20397, 1), (20398, 3), (20399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero102F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos102F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck102F

#print axioms MonskyCheck102F.sel_zero102F
#print axioms MonskyCheck102F.sel_pos102F
