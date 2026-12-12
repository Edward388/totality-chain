/-
  bsd/MonskyCheck892F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 178201 ≤ n ≤ 178400, the lists of
  bsd/MonskyCheck892, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero892F   s₂(n) = 0 for every n in zeroList
    sel_pos892F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck892F
open MonskyCheck MonskyFast

def zeroList : List Nat := [178201, 178202, 178211, 178235, 178242, 178251, 178257, 178258, 178259, 178266, 178282, 178283, 178291, 178298, 178305, 178307, 178314, 178315, 178321, 178322, 178323, 178329, 178330, 178337, 178338, 178339, 178346, 178363, 178369, 178370, 178378, 178379, 178386]
def posList : List (Nat × Nat) := [(178203, 2), (178205, 3), (178206, 1), (178207, 1), (178210, 2), (178214, 1), (178217, 2), (178219, 2), (178221, 1), (178222, 1), (178223, 1), (178226, 2), (178229, 3), (178230, 1), (178231, 1), (178234, 2), (178237, 3), (178238, 1), (178239, 1), (178241, 2), (178243, 2), (178246, 1), (178247, 1), (178249, 2), (178253, 1), (178255, 1), (178261, 1), (178265, 2), (178267, 2), (178269, 1), (178270, 1), (178271, 1), (178274, 2), (178277, 1), (178278, 1), (178279, 3), (178285, 3), (178286, 1), (178287, 1), (178289, 2), (178293, 1), (178294, 1), (178297, 2), (178301, 1), (178302, 1), (178303, 1), (178306, 2), (178309, 1), (178310, 1), (178318, 3), (178319, 3), (178327, 1), (178331, 2), (178333, 1), (178341, 1), (178342, 1), (178343, 1), (178345, 2), (178347, 2), (178349, 1), (178351, 1), (178355, 2), (178357, 1), (178358, 1), (178359, 1), (178361, 2), (178365, 1), (178366, 1), (178367, 1), (178373, 1), (178374, 1), (178377, 2), (178381, 1), (178382, 3), (178383, 3), (178385, 2), (178387, 2), (178390, 1), (178391, 1), (178393, 2), (178394, 2), (178395, 2), (178397, 1), (178399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero892F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos892F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck892F

#print axioms MonskyCheck892F.sel_zero892F
#print axioms MonskyCheck892F.sel_pos892F
