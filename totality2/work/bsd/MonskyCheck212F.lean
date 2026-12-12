/-
  bsd/MonskyCheck212F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 42201 ≤ n ≤ 42400, the lists of
  bsd/MonskyCheck212, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero212F   s₂(n) = 0 for every n in zeroList
    sel_pos212F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck212F
open MonskyCheck MonskyFast

def zeroList : List Nat := [42202, 42226, 42227, 42234, 42235, 42243, 42249, 42251, 42258, 42259, 42283, 42290, 42297, 42298, 42299, 42306, 42307, 42313, 42314, 42321, 42323, 42331, 42339, 42355, 42361, 42362, 42370, 42371, 42379, 42393, 42394]
def posList : List (Nat × Nat) := [(42203, 2), (42205, 1), (42206, 1), (42207, 1), (42209, 2), (42211, 4), (42213, 1), (42214, 1), (42215, 1), (42217, 2), (42218, 2), (42221, 1), (42222, 1), (42223, 1), (42230, 3), (42231, 1), (42233, 2), (42239, 1), (42241, 2), (42242, 2), (42245, 1), (42247, 1), (42253, 1), (42254, 1), (42257, 2), (42261, 1), (42262, 1), (42263, 1), (42265, 2), (42266, 2), (42267, 2), (42269, 1), (42270, 1), (42271, 1), (42274, 2), (42277, 1), (42278, 1), (42279, 1), (42281, 2), (42285, 1), (42286, 1), (42289, 2), (42293, 1), (42294, 1), (42295, 1), (42301, 1), (42302, 1), (42303, 1), (42305, 2), (42310, 1), (42311, 1), (42315, 2), (42317, 1), (42319, 1), (42322, 2), (42326, 1), (42329, 2), (42330, 2), (42333, 1), (42334, 1), (42335, 1), (42337, 2), (42338, 2), (42341, 1), (42342, 3), (42343, 3), (42346, 2), (42347, 4), (42349, 1), (42351, 1), (42353, 4), (42357, 3), (42358, 1), (42359, 1), (42365, 3), (42366, 1), (42367, 1), (42369, 2), (42373, 1), (42374, 1), (42377, 2), (42378, 2), (42382, 1), (42383, 1), (42386, 2), (42387, 2), (42389, 1), (42391, 1), (42395, 2), (42397, 1), (42398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero212F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos212F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck212F

#print axioms MonskyCheck212F.sel_zero212F
#print axioms MonskyCheck212F.sel_pos212F
