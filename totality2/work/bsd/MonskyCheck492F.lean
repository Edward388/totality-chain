/-
  bsd/MonskyCheck492F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 98201 ≤ n ≤ 98400, the lists of
  bsd/MonskyCheck492, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero492F   s₂(n) = 0 for every n in zeroList
    sel_pos492F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck492F
open MonskyCheck MonskyFast

def zeroList : List Nat := [98201, 98202, 98211, 98218, 98219, 98227, 98234, 98241, 98249, 98251, 98266, 98267, 98273, 98290, 98291, 98299, 98306, 98313, 98314, 98323, 98329, 98330, 98331, 98337, 98339, 98346, 98347, 98353, 98355, 98371, 98378, 98385, 98387]
def posList : List (Nat × Nat) := [(98203, 2), (98205, 1), (98206, 1), (98207, 1), (98209, 2), (98210, 2), (98213, 1), (98214, 3), (98215, 3), (98221, 1), (98222, 1), (98223, 1), (98229, 1), (98230, 1), (98231, 1), (98233, 2), (98237, 1), (98238, 1), (98239, 3), (98242, 2), (98243, 2), (98246, 1), (98247, 1), (98254, 1), (98255, 1), (98257, 2), (98258, 4), (98259, 2), (98261, 3), (98263, 1), (98265, 2), (98269, 1), (98270, 1), (98274, 2), (98277, 1), (98278, 1), (98279, 3), (98281, 2), (98282, 2), (98285, 1), (98286, 1), (98287, 1), (98293, 1), (98295, 1), (98297, 2), (98301, 1), (98302, 1), (98303, 1), (98305, 2), (98309, 3), (98310, 1), (98311, 1), (98317, 1), (98318, 1), (98319, 3), (98321, 2), (98322, 2), (98326, 1), (98327, 1), (98333, 1), (98335, 3), (98338, 2), (98341, 1), (98342, 1), (98345, 2), (98349, 1), (98351, 1), (98354, 2), (98357, 1), (98359, 3), (98362, 2), (98363, 2), (98365, 1), (98366, 1), (98367, 1), (98369, 2), (98374, 1), (98377, 2), (98381, 1), (98382, 1), (98383, 1), (98386, 2), (98389, 1), (98390, 1), (98391, 1), (98393, 2), (98395, 2), (98398, 1), (98399, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero492F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos492F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck492F

#print axioms MonskyCheck492F.sel_zero492F
#print axioms MonskyCheck492F.sel_pos492F
