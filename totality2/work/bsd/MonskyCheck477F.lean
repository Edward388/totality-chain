/-
  bsd/MonskyCheck477F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 95201 ≤ n ≤ 95400, the lists of
  bsd/MonskyCheck477, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero477F   s₂(n) = 0 for every n in zeroList
    sel_pos477F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck477F
open MonskyCheck MonskyFast

def zeroList : List Nat := [95201, 95203, 95209, 95219, 95226, 95235, 95242, 95249, 95251, 95258, 95259, 95267, 95291, 95298, 95299, 95306, 95307, 95313, 95315, 95323, 95330, 95331, 95339, 95347, 95361, 95379, 95386, 95387]
def posList : List (Nat × Nat) := [(95205, 1), (95206, 1), (95210, 2), (95213, 1), (95214, 1), (95215, 1), (95217, 2), (95218, 2), (95221, 1), (95222, 1), (95223, 1), (95230, 3), (95231, 1), (95233, 2), (95234, 4), (95237, 1), (95239, 1), (95241, 2), (95243, 2), (95245, 1), (95246, 1), (95253, 1), (95254, 3), (95255, 1), (95257, 2), (95261, 1), (95262, 1), (95263, 3), (95266, 2), (95269, 1), (95270, 1), (95271, 1), (95273, 2), (95277, 1), (95278, 1), (95279, 1), (95281, 2), (95282, 2), (95285, 1), (95286, 1), (95287, 1), (95289, 2), (95290, 2), (95293, 1), (95294, 1), (95295, 1), (95297, 2), (95302, 3), (95303, 1), (95309, 1), (95311, 1), (95314, 2), (95317, 1), (95318, 1), (95321, 2), (95322, 2), (95326, 1), (95327, 1), (95329, 2), (95333, 1), (95334, 3), (95335, 1), (95338, 2), (95341, 1), (95342, 1), (95343, 1), (95345, 2), (95349, 1), (95351, 1), (95353, 2), (95357, 1), (95358, 1), (95359, 1), (95362, 2), (95363, 2), (95365, 1), (95366, 1), (95367, 1), (95369, 2), (95371, 2), (95374, 1), (95377, 2), (95378, 2), (95381, 1), (95383, 1), (95385, 2), (95389, 1), (95390, 1), (95393, 2), (95394, 2), (95395, 2), (95397, 1), (95398, 1), (95399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero477F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos477F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck477F

#print axioms MonskyCheck477F.sel_zero477F
#print axioms MonskyCheck477F.sel_pos477F
