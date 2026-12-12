/-
  bsd/MonskyCheck312F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 62201 ≤ n ≤ 62400, the lists of
  bsd/MonskyCheck312, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero312F   s₂(n) = 0 for every n in zeroList
    sel_pos312F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck312F
open MonskyCheck MonskyFast

def zeroList : List Nat := [62202, 62210, 62211, 62219, 62241, 62243, 62249, 62251, 62259, 62274, 62290, 62291, 62299, 62313, 62314, 62322, 62323, 62330, 62331, 62339, 62347, 62355, 62362, 62363, 62378, 62387, 62393, 62394]
def posList : List (Nat × Nat) := [(62201, 2), (62203, 2), (62205, 1), (62206, 1), (62207, 1), (62209, 2), (62213, 1), (62214, 3), (62215, 1), (62218, 2), (62221, 1), (62222, 1), (62223, 1), (62227, 2), (62229, 1), (62231, 1), (62233, 2), (62237, 1), (62238, 1), (62239, 1), (62242, 2), (62245, 1), (62246, 1), (62247, 1), (62254, 1), (62255, 1), (62257, 2), (62258, 2), (62261, 1), (62263, 1), (62265, 2), (62266, 2), (62267, 2), (62269, 3), (62270, 1), (62273, 2), (62277, 1), (62278, 1), (62281, 2), (62282, 2), (62283, 2), (62285, 1), (62286, 1), (62287, 3), (62293, 1), (62294, 1), (62295, 1), (62297, 2), (62301, 1), (62302, 1), (62303, 1), (62305, 2), (62306, 2), (62309, 3), (62310, 1), (62311, 1), (62317, 1), (62318, 1), (62319, 1), (62321, 2), (62326, 1), (62327, 1), (62329, 2), (62333, 1), (62335, 3), (62337, 2), (62338, 2), (62341, 1), (62342, 1), (62345, 2), (62346, 2), (62349, 1), (62351, 1), (62353, 2), (62354, 2), (62357, 1), (62358, 1), (62359, 1), (62365, 1), (62366, 1), (62367, 1), (62369, 2), (62371, 2), (62373, 1), (62374, 1), (62381, 1), (62382, 1), (62383, 1), (62385, 2), (62386, 2), (62389, 3), (62390, 1), (62391, 1), (62395, 2), (62398, 1), (62399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero312F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos312F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck312F

#print axioms MonskyCheck312F.sel_zero312F
#print axioms MonskyCheck312F.sel_pos312F
