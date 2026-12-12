/-
  bsd/MonskyCheck382F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 76201 ≤ n ≤ 76400, the lists of
  bsd/MonskyCheck382, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero382F   s₂(n) = 0 for every n in zeroList
    sel_pos382F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck382F
open MonskyCheck MonskyFast

def zeroList : List Nat := [76209, 76210, 76211, 76218, 76227, 76233, 76235, 76242, 76243, 76259, 76265, 76267, 76274, 76283, 76290, 76291, 76298, 76305, 76315, 76330, 76346, 76353, 76361, 76363, 76371, 76378, 76379, 76386, 76387, 76394, 76395]
def posList : List (Nat × Nat) := [(76201, 2), (76202, 2), (76205, 3), (76206, 1), (76207, 1), (76213, 1), (76214, 1), (76215, 1), (76217, 2), (76222, 3), (76223, 3), (76226, 2), (76229, 1), (76231, 1), (76234, 2), (76237, 1), (76238, 1), (76241, 2), (76245, 3), (76246, 3), (76247, 1), (76249, 2), (76251, 2), (76253, 1), (76254, 1), (76255, 1), (76258, 2), (76261, 1), (76262, 3), (76263, 1), (76269, 1), (76270, 1), (76271, 1), (76273, 2), (76277, 1), (76278, 1), (76279, 1), (76281, 2), (76282, 2), (76285, 1), (76286, 1), (76287, 1), (76289, 2), (76294, 1), (76295, 1), (76297, 2), (76299, 2), (76301, 3), (76303, 1), (76306, 2), (76307, 2), (76309, 3), (76310, 1), (76314, 2), (76317, 1), (76318, 1), (76319, 1), (76321, 2), (76322, 2), (76323, 2), (76326, 3), (76327, 1), (76331, 2), (76333, 1), (76334, 1), (76335, 1), (76337, 2), (76339, 2), (76341, 1), (76343, 1), (76345, 2), (76349, 1), (76354, 2), (76355, 2), (76357, 3), (76358, 3), (76359, 1), (76362, 2), (76366, 1), (76367, 1), (76369, 2), (76370, 2), (76373, 1), (76377, 2), (76381, 1), (76382, 1), (76385, 2), (76389, 1), (76390, 1), (76393, 2), (76397, 1), (76398, 1), (76399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero382F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos382F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck382F

#print axioms MonskyCheck382F.sel_zero382F
#print axioms MonskyCheck382F.sel_pos382F
