/-
  bsd/MonskyCheck577F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 115201 ≤ n ≤ 115400, the lists of
  bsd/MonskyCheck577, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero577F   s₂(n) = 0 for every n in zeroList
    sel_pos577F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck577F
open MonskyCheck MonskyFast

def zeroList : List Nat := [115203, 115211, 115226, 115233, 115241, 115242, 115251, 115259, 115266, 115273, 115274, 115305, 115306, 115307, 115314, 115315, 115323, 115330, 115331, 115339, 115345, 115354, 115363, 115369, 115377, 115379, 115385, 115386, 115387]
def posList : List (Nat × Nat) := [(115201, 2), (115202, 2), (115205, 3), (115206, 1), (115207, 3), (115210, 2), (115213, 1), (115214, 1), (115215, 3), (115219, 2), (115221, 3), (115222, 1), (115223, 1), (115229, 1), (115230, 1), (115231, 1), (115234, 2), (115235, 2), (115237, 1), (115238, 1), (115239, 1), (115243, 2), (115246, 1), (115247, 1), (115249, 2), (115253, 1), (115255, 1), (115257, 2), (115261, 1), (115262, 3), (115265, 2), (115267, 2), (115269, 1), (115270, 1), (115271, 1), (115277, 3), (115278, 1), (115279, 1), (115282, 2), (115283, 2), (115285, 1), (115286, 1), (115287, 1), (115289, 2), (115291, 2), (115293, 1), (115294, 3), (115295, 1), (115298, 2), (115301, 1), (115302, 1), (115303, 1), (115309, 1), (115310, 1), (115318, 1), (115319, 1), (115321, 2), (115327, 1), (115329, 2), (115333, 1), (115334, 1), (115337, 2), (115338, 2), (115341, 1), (115342, 1), (115343, 1), (115347, 2), (115349, 1), (115355, 2), (115357, 1), (115358, 1), (115359, 1), (115361, 2), (115365, 1), (115366, 1), (115367, 1), (115370, 2), (115373, 3), (115374, 1), (115378, 2), (115381, 3), (115382, 1), (115383, 1), (115390, 3), (115391, 3), (115393, 2), (115394, 2), (115397, 1), (115399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero577F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos577F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck577F

#print axioms MonskyCheck577F.sel_zero577F
#print axioms MonskyCheck577F.sel_pos577F
