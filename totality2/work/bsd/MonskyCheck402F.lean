/-
  bsd/MonskyCheck402F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 80201 ≤ n ≤ 80400, the lists of
  bsd/MonskyCheck402, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero402F   s₂(n) = 0 for every n in zeroList
    sel_pos402F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck402F
open MonskyCheck MonskyFast

def zeroList : List Nat := [80203, 80219, 80227, 80241, 80242, 80243, 80251, 80281, 80291, 80314, 80315, 80330, 80331, 80346, 80347, 80353, 80355, 80362, 80363, 80371, 80377, 80378, 80387, 80394, 80395]
def posList : List (Nat × Nat) := [(80201, 2), (80202, 2), (80205, 1), (80206, 1), (80207, 1), (80209, 2), (80210, 2), (80211, 2), (80214, 1), (80215, 1), (80218, 2), (80221, 1), (80222, 1), (80229, 1), (80230, 1), (80231, 1), (80233, 2), (80234, 2), (80237, 1), (80238, 1), (80239, 1), (80245, 1), (80246, 1), (80247, 1), (80249, 2), (80254, 1), (80255, 1), (80257, 2), (80258, 2), (80259, 2), (80261, 1), (80263, 1), (80265, 2), (80266, 2), (80267, 2), (80269, 1), (80270, 1), (80273, 2), (80274, 2), (80277, 1), (80278, 1), (80279, 1), (80282, 2), (80283, 2), (80285, 1), (80286, 1), (80287, 1), (80290, 2), (80293, 1), (80294, 3), (80295, 3), (80297, 2), (80299, 2), (80301, 1), (80302, 1), (80303, 1), (80305, 2), (80306, 2), (80309, 1), (80310, 1), (80313, 2), (80317, 1), (80318, 3), (80319, 1), (80321, 2), (80322, 2), (80323, 2), (80326, 1), (80327, 1), (80329, 2), (80333, 1), (80335, 1), (80337, 2), (80338, 2), (80339, 2), (80341, 1), (80345, 2), (80349, 1), (80351, 1), (80354, 2), (80357, 1), (80358, 1), (80359, 1), (80365, 1), (80366, 1), (80367, 1), (80369, 2), (80373, 3), (80374, 1), (80381, 1), (80382, 1), (80383, 3), (80385, 2), (80386, 2), (80389, 1), (80390, 1), (80391, 1), (80393, 2), (80398, 1), (80399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero402F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos402F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck402F

#print axioms MonskyCheck402F.sel_zero402F
#print axioms MonskyCheck402F.sel_pos402F
