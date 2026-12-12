/-
  bsd/MonskyCheck82F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 16201 ≤ n ≤ 16400, the lists of
  bsd/MonskyCheck82, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero82F   s₂(n) = 0 for every n in zeroList
    sel_pos82F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck82F
open MonskyCheck MonskyFast

def zeroList : List Nat := [16202, 16203, 16210, 16233, 16234, 16242, 16243, 16251, 16257, 16258, 16267, 16283, 16289, 16291, 16297, 16305, 16307, 16313, 16314, 16321, 16323, 16329, 16330, 16338, 16339, 16345, 16354, 16363, 16370, 16377, 16386, 16387, 16395]
def posList : List (Nat × Nat) := [(16201, 4), (16205, 1), (16206, 3), (16207, 1), (16211, 2), (16213, 1), (16215, 1), (16217, 2), (16221, 1), (16222, 1), (16223, 1), (16226, 2), (16229, 1), (16230, 1), (16231, 1), (16235, 2), (16237, 3), (16238, 3), (16239, 1), (16241, 2), (16246, 1), (16247, 1), (16249, 2), (16253, 1), (16255, 1), (16259, 2), (16261, 1), (16262, 1), (16265, 2), (16266, 2), (16269, 1), (16270, 1), (16271, 1), (16273, 2), (16274, 2), (16277, 1), (16278, 3), (16279, 3), (16282, 2), (16285, 1), (16286, 1), (16287, 1), (16293, 1), (16294, 1), (16295, 1), (16298, 2), (16301, 1), (16302, 1), (16303, 3), (16306, 2), (16309, 1), (16310, 1), (16311, 1), (16315, 2), (16318, 1), (16319, 1), (16322, 2), (16327, 1), (16331, 2), (16333, 1), (16334, 1), (16341, 1), (16342, 1), (16343, 1), (16346, 2), (16347, 2), (16349, 1), (16351, 1), (16355, 2), (16357, 1), (16358, 1), (16359, 1), (16361, 2), (16365, 1), (16367, 1), (16369, 2), (16373, 1), (16374, 1), (16378, 2), (16379, 2), (16381, 1), (16382, 1), (16383, 1), (16385, 2), (16390, 1), (16391, 1), (16394, 2), (16397, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero82F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos82F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck82F

#print axioms MonskyCheck82F.sel_zero82F
#print axioms MonskyCheck82F.sel_pos82F
