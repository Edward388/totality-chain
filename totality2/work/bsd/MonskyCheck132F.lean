/-
  bsd/MonskyCheck132F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 26201 ≤ n ≤ 26400, the lists of
  bsd/MonskyCheck132, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero132F   s₂(n) = 0 for every n in zeroList
    sel_pos132F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck132F
open MonskyCheck MonskyFast

def zeroList : List Nat := [26202, 26203, 26210, 26218, 26227, 26234, 26241, 26251, 26258, 26259, 26266, 26267, 26273, 26274, 26314, 26322, 26323, 26330, 26337, 26338, 26339, 26347, 26355, 26363, 26371, 26387, 26394]
def posList : List (Nat × Nat) := [(26201, 2), (26205, 1), (26206, 1), (26207, 3), (26209, 2), (26211, 2), (26213, 1), (26214, 1), (26219, 2), (26221, 1), (26222, 3), (26223, 1), (26229, 1), (26230, 1), (26231, 3), (26233, 2), (26237, 1), (26238, 1), (26239, 1), (26242, 2), (26243, 2), (26245, 3), (26246, 3), (26247, 3), (26249, 2), (26254, 1), (26255, 1), (26261, 1), (26263, 1), (26265, 2), (26269, 1), (26270, 1), (26277, 1), (26278, 1), (26279, 1), (26281, 2), (26282, 2), (26283, 2), (26285, 1), (26286, 3), (26287, 1), (26290, 2), (26291, 2), (26293, 1), (26294, 1), (26295, 1), (26297, 2), (26301, 1), (26302, 1), (26303, 1), (26305, 2), (26306, 2), (26309, 1), (26310, 1), (26311, 1), (26315, 2), (26317, 1), (26318, 1), (26319, 1), (26321, 2), (26326, 1), (26327, 3), (26329, 4), (26331, 2), (26333, 3), (26335, 1), (26341, 1), (26342, 1), (26345, 2), (26346, 2), (26349, 1), (26351, 1), (26354, 2), (26357, 1), (26358, 3), (26359, 1), (26365, 1), (26366, 1), (26367, 1), (26369, 2), (26373, 1), (26374, 1), (26377, 2), (26381, 1), (26382, 1), (26383, 1), (26385, 2), (26386, 2), (26389, 1), (26390, 1), (26391, 1), (26393, 2), (26395, 2), (26398, 1), (26399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero132F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos132F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck132F

#print axioms MonskyCheck132F.sel_zero132F
#print axioms MonskyCheck132F.sel_pos132F
