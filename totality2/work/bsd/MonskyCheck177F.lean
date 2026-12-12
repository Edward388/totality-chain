/-
  bsd/MonskyCheck177F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 35201 ≤ n ≤ 35400, the lists of
  bsd/MonskyCheck177, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero177F   s₂(n) = 0 for every n in zeroList
    sel_pos177F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck177F
open MonskyCheck MonskyFast

def zeroList : List Nat := [35202, 35203, 35227, 35233, 35242, 35243, 35251, 35259, 35266, 35267, 35283, 35291, 35299, 35305, 35306, 35313, 35323, 35330, 35331, 35337, 35338, 35339, 35347, 35354, 35355, 35363, 35385]
def posList : List (Nat × Nat) := [(35201, 2), (35205, 1), (35206, 1), (35207, 1), (35209, 4), (35210, 2), (35213, 1), (35214, 1), (35215, 1), (35218, 2), (35219, 2), (35221, 1), (35222, 1), (35223, 1), (35229, 1), (35230, 1), (35234, 2), (35237, 1), (35238, 1), (35239, 1), (35241, 2), (35245, 1), (35246, 1), (35247, 1), (35249, 2), (35254, 1), (35255, 3), (35257, 2), (35261, 3), (35263, 1), (35265, 2), (35269, 3), (35270, 1), (35273, 2), (35274, 2), (35277, 1), (35278, 1), (35279, 1), (35281, 2), (35282, 2), (35285, 1), (35286, 3), (35290, 2), (35293, 3), (35294, 3), (35295, 1), (35297, 2), (35302, 3), (35303, 1), (35309, 1), (35310, 1), (35311, 1), (35314, 2), (35315, 2), (35317, 1), (35318, 1), (35319, 1), (35326, 3), (35327, 1), (35333, 1), (35335, 1), (35341, 1), (35342, 3), (35345, 2), (35346, 2), (35349, 1), (35351, 1), (35353, 2), (35357, 1), (35358, 1), (35359, 1), (35362, 2), (35365, 1), (35366, 1), (35367, 1), (35369, 4), (35371, 2), (35373, 1), (35374, 1), (35377, 2), (35381, 1), (35382, 1), (35383, 3), (35386, 2), (35387, 2), (35389, 1), (35390, 1), (35391, 1), (35393, 2), (35394, 2), (35395, 2), (35398, 3), (35399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero177F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos177F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck177F

#print axioms MonskyCheck177F.sel_zero177F
#print axioms MonskyCheck177F.sel_pos177F
