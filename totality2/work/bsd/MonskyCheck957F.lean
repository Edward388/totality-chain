/-
  bsd/MonskyCheck957F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 191201 ≤ n ≤ 191400, the lists of
  bsd/MonskyCheck957, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero957F   s₂(n) = 0 for every n in zeroList
    sel_pos957F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck957F
open MonskyCheck MonskyFast

def zeroList : List Nat := [191202, 191203, 191209, 191211, 191217, 191218, 191219, 191226, 191227, 191235, 191242, 191243, 191251, 191257, 191258, 191267, 191273, 191274, 191282, 191283, 191290, 191291, 191298, 191299, 191307, 191315, 191323, 191339, 191346, 191347, 191354, 191355, 191362, 191370, 191377, 191378, 191387, 191393]
def posList : List (Nat × Nat) := [(191201, 2), (191206, 1), (191207, 1), (191210, 2), (191213, 1), (191215, 1), (191221, 1), (191222, 1), (191229, 1), (191230, 1), (191231, 1), (191233, 2), (191234, 2), (191237, 1), (191238, 3), (191245, 1), (191246, 1), (191249, 2), (191253, 1), (191254, 1), (191255, 1), (191261, 1), (191262, 1), (191263, 1), (191265, 2), (191266, 2), (191269, 3), (191270, 1), (191271, 1), (191278, 1), (191279, 1), (191281, 2), (191285, 1), (191287, 1), (191289, 2), (191293, 1), (191294, 1), (191297, 2), (191302, 1), (191303, 3), (191305, 2), (191306, 2), (191309, 3), (191310, 1), (191311, 1), (191314, 2), (191317, 1), (191319, 1), (191321, 2), (191326, 3), (191327, 1), (191329, 2), (191333, 1), (191334, 1), (191335, 1), (191337, 2), (191338, 2), (191341, 1), (191342, 1), (191343, 1), (191351, 1), (191353, 2), (191357, 1), (191359, 3), (191361, 2), (191363, 2), (191365, 1), (191366, 1), (191369, 2), (191371, 2), (191373, 1), (191374, 3), (191379, 2), (191381, 3), (191382, 3), (191383, 1), (191386, 4), (191389, 1), (191390, 1), (191391, 1), (191395, 2), (191397, 1), (191398, 1), (191399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero957F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos957F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck957F

#print axioms MonskyCheck957F.sel_zero957F
#print axioms MonskyCheck957F.sel_pos957F
