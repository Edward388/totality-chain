/-
  bsd/MonskyCheck227F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 45201 ≤ n ≤ 45400, the lists of
  bsd/MonskyCheck227, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero227F   s₂(n) = 0 for every n in zeroList
    sel_pos227F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck227F
open MonskyCheck MonskyFast

def zeroList : List Nat := [45203, 45210, 45226, 45242, 45249, 45251, 45258, 45259, 45265, 45266, 45273, 45274, 45282, 45298, 45307, 45314, 45321, 45322, 45323, 45331, 45338, 45345, 45347, 45353, 45355, 45362, 45371, 45393, 45395]
def posList : List (Nat × Nat) := [(45201, 2), (45202, 2), (45205, 3), (45206, 1), (45209, 2), (45211, 2), (45213, 1), (45214, 1), (45215, 1), (45217, 2), (45218, 2), (45219, 2), (45221, 1), (45222, 3), (45223, 3), (45229, 1), (45230, 1), (45231, 1), (45233, 2), (45235, 2), (45237, 1), (45238, 1), (45239, 1), (45241, 2), (45245, 3), (45246, 1), (45247, 1), (45255, 1), (45257, 2), (45262, 1), (45263, 1), (45267, 2), (45269, 3), (45271, 1), (45277, 1), (45278, 1), (45281, 2), (45283, 2), (45285, 1), (45286, 1), (45287, 1), (45289, 2), (45290, 2), (45291, 2), (45293, 1), (45294, 1), (45295, 1), (45299, 2), (45301, 3), (45302, 1), (45303, 1), (45305, 2), (45309, 1), (45310, 1), (45311, 1), (45313, 4), (45317, 1), (45318, 1), (45319, 1), (45326, 1), (45327, 1), (45329, 2), (45330, 2), (45334, 1), (45335, 1), (45337, 2), (45339, 2), (45341, 1), (45343, 1), (45346, 2), (45349, 3), (45354, 2), (45357, 1), (45358, 1), (45359, 1), (45361, 2), (45363, 2), (45365, 1), (45366, 3), (45367, 1), (45370, 2), (45377, 2), (45379, 2), (45381, 1), (45382, 1), (45383, 1), (45385, 2), (45386, 2), (45389, 1), (45390, 1), (45391, 1), (45394, 2), (45397, 1), (45398, 1), (45399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero227F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos227F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck227F

#print axioms MonskyCheck227F.sel_zero227F
#print axioms MonskyCheck227F.sel_pos227F
