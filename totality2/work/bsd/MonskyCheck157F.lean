/-
  bsd/MonskyCheck157F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 31201 ≤ n ≤ 31400, the lists of
  bsd/MonskyCheck157, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero157F   s₂(n) = 0 for every n in zeroList
    sel_pos157F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck157F
open MonskyCheck MonskyFast

def zeroList : List Nat := [31209, 31217, 31219, 31226, 31233, 31235, 31242, 31251, 31258, 31259, 31267, 31273, 31274, 31281, 31283, 31289, 31299, 31305, 31306, 31307, 31314, 31315, 31322, 31323, 31330, 31331, 31361, 31362, 31370, 31371, 31377, 31378, 31379, 31387, 31394, 31395]
def posList : List (Nat × Nat) := [(31201, 4), (31202, 2), (31206, 1), (31207, 1), (31210, 2), (31214, 1), (31215, 1), (31222, 1), (31223, 1), (31227, 2), (31229, 1), (31231, 1), (31234, 2), (31237, 1), (31238, 1), (31241, 2), (31243, 2), (31245, 1), (31246, 3), (31247, 1), (31249, 2), (31253, 1), (31254, 3), (31255, 1), (31261, 1), (31263, 1), (31269, 1), (31270, 1), (31271, 1), (31277, 1), (31278, 1), (31279, 1), (31282, 2), (31285, 1), (31286, 1), (31287, 1), (31290, 2), (31291, 2), (31294, 1), (31295, 1), (31297, 2), (31298, 2), (31301, 3), (31303, 3), (31309, 1), (31310, 1), (31313, 2), (31317, 1), (31318, 1), (31319, 1), (31321, 2), (31326, 1), (31327, 1), (31333, 1), (31334, 1), (31335, 3), (31337, 2), (31341, 1), (31342, 1), (31343, 1), (31345, 2), (31346, 2), (31349, 1), (31351, 1), (31353, 2), (31354, 2), (31355, 2), (31357, 1), (31358, 1), (31359, 1), (31363, 2), (31366, 1), (31367, 3), (31369, 2), (31373, 1), (31381, 1), (31382, 1), (31385, 2), (31386, 2), (31389, 1), (31390, 1), (31391, 1), (31393, 2), (31397, 1), (31398, 3), (31399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero157F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos157F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck157F

#print axioms MonskyCheck157F.sel_zero157F
#print axioms MonskyCheck157F.sel_pos157F
