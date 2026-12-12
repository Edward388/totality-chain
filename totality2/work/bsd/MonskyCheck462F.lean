/-
  bsd/MonskyCheck462F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 92201 ≤ n ≤ 92400, the lists of
  bsd/MonskyCheck462, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero462F   s₂(n) = 0 for every n in zeroList
    sel_pos462F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck462F
open MonskyCheck MonskyFast

def zeroList : List Nat := [92203, 92210, 92211, 92217, 92219, 92226, 92227, 92234, 92235, 92243, 92251, 92257, 92258, 92266, 92282, 92289, 92290, 92299, 92307, 92314, 92315, 92339, 92346, 92347, 92354, 92361, 92362, 92363, 92370, 92371, 92378, 92387, 92395]
def posList : List (Nat × Nat) := [(92201, 2), (92206, 1), (92207, 1), (92209, 2), (92213, 1), (92215, 1), (92221, 1), (92222, 1), (92229, 1), (92230, 1), (92231, 1), (92233, 2), (92237, 1), (92238, 1), (92239, 1), (92242, 2), (92245, 1), (92246, 1), (92247, 1), (92249, 2), (92253, 1), (92254, 3), (92255, 1), (92261, 1), (92262, 1), (92263, 1), (92265, 2), (92269, 1), (92270, 1), (92271, 1), (92273, 2), (92278, 1), (92279, 1), (92281, 2), (92283, 2), (92285, 1), (92287, 1), (92291, 2), (92293, 1), (92294, 1), (92297, 2), (92298, 2), (92301, 1), (92302, 1), (92303, 1), (92305, 2), (92306, 2), (92309, 1), (92310, 1), (92311, 1), (92317, 1), (92318, 3), (92319, 1), (92321, 2), (92326, 1), (92327, 3), (92329, 2), (92330, 2), (92333, 1), (92334, 1), (92335, 1), (92337, 2), (92338, 4), (92341, 1), (92342, 1), (92343, 1), (92345, 2), (92351, 1), (92353, 2), (92355, 2), (92357, 1), (92359, 1), (92366, 1), (92369, 2), (92373, 1), (92374, 1), (92377, 2), (92379, 2), (92381, 1), (92382, 1), (92383, 1), (92386, 2), (92389, 1), (92390, 1), (92391, 1), (92393, 2), (92397, 1), (92398, 1), (92399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero462F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos462F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck462F

#print axioms MonskyCheck462F.sel_zero462F
#print axioms MonskyCheck462F.sel_pos462F
