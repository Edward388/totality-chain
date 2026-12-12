/-
  bsd/MonskyCheck217F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 43201 ≤ n ≤ 43400, the lists of
  bsd/MonskyCheck217, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero217F   s₂(n) = 0 for every n in zeroList
    sel_pos217F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck217F
open MonskyCheck MonskyFast

def zeroList : List Nat := [43210, 43211, 43219, 43226, 43233, 43235, 43241, 43242, 43257, 43259, 43266, 43283, 43291, 43305, 43314, 43315, 43322, 43329, 43331, 43338, 43361, 43370, 43377, 43387, 43394]
def posList : List (Nat × Nat) := [(43201, 2), (43202, 2), (43203, 2), (43205, 3), (43206, 1), (43207, 1), (43213, 1), (43214, 1), (43215, 1), (43217, 2), (43221, 1), (43222, 1), (43223, 1), (43229, 1), (43230, 1), (43231, 1), (43234, 2), (43237, 1), (43238, 1), (43239, 1), (43243, 2), (43246, 3), (43247, 1), (43249, 2), (43251, 2), (43253, 1), (43255, 1), (43258, 2), (43261, 1), (43262, 1), (43265, 2), (43269, 1), (43270, 1), (43271, 1), (43273, 2), (43274, 2), (43277, 3), (43278, 1), (43279, 3), (43282, 2), (43285, 1), (43286, 1), (43287, 1), (43289, 4), (43293, 1), (43294, 1), (43295, 1), (43297, 2), (43298, 2), (43301, 1), (43302, 1), (43303, 1), (43306, 2), (43307, 2), (43309, 1), (43310, 1), (43311, 1), (43313, 2), (43319, 1), (43321, 2), (43323, 2), (43327, 1), (43330, 2), (43333, 3), (43334, 1), (43337, 2), (43339, 2), (43341, 1), (43342, 1), (43343, 3), (43345, 2), (43346, 2), (43347, 2), (43349, 1), (43351, 1), (43354, 2), (43355, 2), (43357, 1), (43358, 1), (43359, 1), (43363, 2), (43366, 1), (43367, 3), (43369, 2), (43373, 1), (43374, 1), (43379, 2), (43381, 1), (43382, 1), (43383, 1), (43385, 2), (43386, 2), (43390, 1), (43391, 1), (43393, 2), (43395, 2), (43397, 1), (43399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero217F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos217F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck217F

#print axioms MonskyCheck217F.sel_zero217F
#print axioms MonskyCheck217F.sel_pos217F
