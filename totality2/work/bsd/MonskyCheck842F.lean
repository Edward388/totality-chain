/-
  bsd/MonskyCheck842F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 168201 ≤ n ≤ 168400, the lists of
  bsd/MonskyCheck842, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero842F   s₂(n) = 0 for every n in zeroList
    sel_pos842F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck842F
open MonskyCheck MonskyFast

def zeroList : List Nat := [168203, 168209, 168211, 168227, 168234, 168235, 168241, 168243, 168249, 168251, 168267, 168283, 168289, 168290, 168297, 168299, 168306, 168321, 168323, 168329, 168331, 168346, 168347, 168362, 168369, 168370, 168377, 168378, 168386, 168393]
def posList : List (Nat × Nat) := [(168202, 2), (168205, 3), (168206, 3), (168207, 1), (168213, 1), (168214, 1), (168215, 1), (168218, 2), (168221, 3), (168223, 1), (168229, 3), (168230, 1), (168231, 1), (168233, 2), (168238, 1), (168239, 1), (168242, 2), (168245, 1), (168247, 1), (168253, 1), (168254, 1), (168257, 2), (168258, 2), (168261, 1), (168262, 1), (168263, 1), (168265, 2), (168269, 1), (168270, 1), (168271, 3), (168274, 2), (168277, 1), (168278, 3), (168279, 1), (168281, 2), (168285, 1), (168286, 1), (168287, 1), (168293, 1), (168294, 1), (168295, 1), (168298, 2), (168301, 1), (168302, 1), (168303, 1), (168305, 4), (168307, 2), (168310, 1), (168313, 2), (168314, 2), (168317, 1), (168319, 1), (168322, 2), (168326, 1), (168330, 2), (168333, 1), (168334, 3), (168335, 1), (168337, 2), (168338, 2), (168339, 2), (168341, 1), (168342, 3), (168343, 3), (168349, 1), (168351, 1), (168353, 2), (168355, 2), (168357, 3), (168358, 1), (168359, 1), (168361, 2), (168365, 1), (168366, 1), (168367, 1), (168371, 2), (168373, 3), (168374, 1), (168379, 2), (168382, 1), (168383, 1), (168385, 2), (168389, 1), (168391, 1), (168394, 2), (168395, 2), (168397, 1), (168398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero842F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos842F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck842F

#print axioms MonskyCheck842F.sel_zero842F
#print axioms MonskyCheck842F.sel_pos842F
