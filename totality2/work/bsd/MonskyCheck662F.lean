/-
  bsd/MonskyCheck662F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 132201 ≤ n ≤ 132400, the lists of
  bsd/MonskyCheck662, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero662F   s₂(n) = 0 for every n in zeroList
    sel_pos662F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck662F
open MonskyCheck MonskyFast

def zeroList : List Nat := [132203, 132211, 132218, 132227, 132234, 132235, 132242, 132249, 132265, 132266, 132281, 132283, 132290, 132297, 132298, 132299, 132305, 132306, 132307, 132331, 132337, 132346, 132347, 132355, 132369, 132370, 132371, 132378, 132386, 132387, 132393, 132394]
def posList : List (Nat × Nat) := [(132205, 1), (132206, 1), (132207, 1), (132209, 2), (132213, 1), (132214, 1), (132215, 3), (132217, 2), (132221, 1), (132222, 1), (132223, 1), (132226, 4), (132229, 1), (132230, 1), (132231, 1), (132233, 2), (132238, 1), (132239, 1), (132241, 2), (132243, 2), (132245, 3), (132247, 1), (132254, 1), (132257, 2), (132258, 2), (132259, 2), (132261, 1), (132262, 1), (132263, 1), (132267, 2), (132269, 1), (132270, 1), (132271, 1), (132274, 2), (132277, 1), (132279, 1), (132285, 1), (132286, 1), (132287, 1), (132289, 2), (132293, 1), (132294, 1), (132295, 1), (132301, 1), (132302, 1), (132303, 1), (132310, 1), (132311, 1), (132313, 2), (132314, 2), (132315, 2), (132317, 1), (132319, 1), (132321, 2), (132322, 2), (132323, 2), (132326, 1), (132329, 2), (132330, 2), (132333, 1), (132334, 3), (132335, 1), (132338, 2), (132339, 2), (132341, 1), (132342, 1), (132343, 1), (132351, 1), (132353, 2), (132357, 1), (132358, 1), (132359, 1), (132361, 2), (132365, 1), (132366, 1), (132367, 1), (132373, 1), (132377, 2), (132379, 4), (132382, 1), (132383, 1), (132385, 2), (132389, 3), (132391, 1), (132395, 2), (132397, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero662F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos662F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck662F

#print axioms MonskyCheck662F.sel_zero662F
#print axioms MonskyCheck662F.sel_pos662F
