/-
  bsd/MonskyCheck732F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 146201 ≤ n ≤ 146400, the lists of
  bsd/MonskyCheck732, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero732F   s₂(n) = 0 for every n in zeroList
    sel_pos732F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck732F
open MonskyCheck MonskyFast

def zeroList : List Nat := [146201, 146203, 146210, 146218, 146226, 146227, 146235, 146243, 146251, 146266, 146274, 146281, 146282, 146283, 146290, 146291, 146298, 146299, 146315, 146323, 146330, 146337, 146338, 146346, 146347, 146361, 146362, 146370, 146371, 146378, 146379, 146386, 146387]
def posList : List (Nat × Nat) := [(146206, 3), (146207, 1), (146209, 2), (146211, 2), (146213, 1), (146215, 1), (146217, 2), (146219, 2), (146221, 1), (146222, 3), (146229, 1), (146230, 1), (146231, 1), (146233, 2), (146237, 1), (146238, 1), (146239, 1), (146242, 2), (146245, 1), (146246, 3), (146249, 2), (146253, 1), (146254, 1), (146255, 1), (146257, 2), (146258, 2), (146261, 1), (146262, 1), (146263, 1), (146267, 2), (146269, 1), (146270, 1), (146271, 1), (146273, 2), (146278, 1), (146279, 3), (146285, 3), (146287, 3), (146293, 1), (146294, 3), (146297, 2), (146301, 1), (146302, 3), (146303, 3), (146305, 4), (146306, 2), (146307, 2), (146309, 1), (146310, 1), (146311, 1), (146317, 1), (146318, 1), (146319, 1), (146321, 2), (146326, 1), (146327, 1), (146329, 2), (146333, 1), (146335, 1), (146339, 2), (146341, 3), (146342, 1), (146343, 1), (146345, 2), (146351, 3), (146353, 2), (146355, 2), (146357, 1), (146359, 1), (146365, 3), (146366, 1), (146369, 2), (146373, 3), (146374, 1), (146377, 2), (146381, 1), (146382, 1), (146383, 1), (146389, 1), (146390, 1), (146391, 1), (146393, 2), (146395, 2), (146397, 1), (146398, 1), (146399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero732F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos732F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck732F

#print axioms MonskyCheck732F.sel_zero732F
#print axioms MonskyCheck732F.sel_pos732F
