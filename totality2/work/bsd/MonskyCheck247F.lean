/-
  bsd/MonskyCheck247F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 49201 ≤ n ≤ 49400, the lists of
  bsd/MonskyCheck247, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero247F   s₂(n) = 0 for every n in zeroList
    sel_pos247F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck247F
open MonskyCheck MonskyFast

def zeroList : List Nat := [49209, 49210, 49211, 49226, 49233, 49242, 49265, 49274, 49281, 49290, 49299, 49307, 49313, 49314, 49321, 49323, 49330, 49331, 49339, 49346, 49353, 49354, 49362, 49363, 49370, 49377, 49385]
def posList : List (Nat × Nat) := [(49201, 2), (49202, 2), (49205, 1), (49206, 1), (49207, 1), (49213, 1), (49214, 1), (49215, 1), (49217, 2), (49218, 2), (49219, 2), (49222, 1), (49223, 1), (49227, 2), (49229, 1), (49231, 1), (49234, 2), (49235, 2), (49237, 3), (49238, 1), (49241, 2), (49243, 2), (49246, 1), (49249, 2), (49251, 2), (49253, 1), (49254, 3), (49255, 1), (49258, 2), (49259, 2), (49261, 1), (49262, 1), (49263, 1), (49267, 2), (49269, 1), (49270, 1), (49271, 1), (49273, 2), (49277, 1), (49278, 1), (49279, 1), (49282, 2), (49283, 2), (49285, 1), (49286, 3), (49287, 1), (49289, 2), (49291, 2), (49295, 1), (49297, 2), (49301, 1), (49303, 1), (49305, 2), (49306, 2), (49309, 3), (49310, 1), (49315, 2), (49317, 1), (49318, 1), (49319, 1), (49322, 2), (49326, 1), (49327, 1), (49333, 1), (49334, 1), (49335, 1), (49337, 2), (49341, 1), (49342, 1), (49345, 2), (49349, 3), (49351, 3), (49355, 2), (49357, 3), (49358, 1), (49359, 1), (49361, 2), (49366, 1), (49367, 1), (49369, 2), (49371, 2), (49373, 3), (49378, 2), (49381, 1), (49382, 1), (49386, 2), (49387, 2), (49389, 1), (49390, 3), (49391, 1), (49393, 2), (49394, 2), (49395, 2), (49397, 1), (49398, 3), (49399, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero247F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos247F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck247F

#print axioms MonskyCheck247F.sel_zero247F
#print axioms MonskyCheck247F.sel_pos247F
