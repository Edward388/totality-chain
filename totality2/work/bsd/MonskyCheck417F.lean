/-
  bsd/MonskyCheck417F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 83201 ≤ n ≤ 83400, the lists of
  bsd/MonskyCheck417, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero417F   s₂(n) = 0 for every n in zeroList
    sel_pos417F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck417F
open MonskyCheck MonskyFast

def zeroList : List Nat := [83203, 83211, 83217, 83219, 83226, 83227, 83242, 83243, 83258, 83267, 83274, 83281, 83289, 83291, 83298, 83299, 83306, 83315, 83323, 83337, 83338, 83339, 83346, 83353, 83355, 83386, 83395]
def posList : List (Nat × Nat) := [(83201, 2), (83206, 1), (83207, 1), (83209, 2), (83210, 2), (83213, 3), (83215, 3), (83218, 2), (83221, 1), (83222, 1), (83229, 1), (83230, 1), (83231, 1), (83233, 2), (83234, 2), (83235, 2), (83237, 1), (83238, 3), (83239, 1), (83245, 3), (83246, 1), (83247, 1), (83249, 2), (83253, 1), (83254, 1), (83255, 1), (83257, 2), (83261, 1), (83262, 1), (83263, 1), (83265, 2), (83266, 2), (83269, 1), (83270, 1), (83271, 1), (83273, 2), (83278, 1), (83279, 3), (83282, 2), (83283, 2), (83285, 1), (83287, 1), (83290, 2), (83293, 1), (83294, 1), (83297, 2), (83301, 1), (83302, 1), (83303, 1), (83305, 2), (83307, 2), (83309, 1), (83310, 1), (83311, 1), (83314, 2), (83318, 1), (83319, 1), (83321, 2), (83326, 1), (83327, 1), (83329, 2), (83330, 2), (83333, 1), (83334, 1), (83335, 1), (83341, 1), (83342, 1), (83343, 1), (83345, 2), (83347, 2), (83351, 1), (83354, 2), (83357, 1), (83359, 1), (83361, 2), (83362, 2), (83363, 2), (83365, 1), (83366, 1), (83370, 2), (83371, 2), (83373, 1), (83374, 1), (83377, 2), (83378, 2), (83379, 2), (83381, 1), (83382, 1), (83383, 1), (83387, 2), (83389, 1), (83390, 1), (83393, 4), (83397, 1), (83399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero417F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos417F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck417F

#print axioms MonskyCheck417F.sel_zero417F
#print axioms MonskyCheck417F.sel_pos417F
