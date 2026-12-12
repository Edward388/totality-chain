/-
  bsd/MonskyCheck147F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 29201 ≤ n ≤ 29400, the lists of
  bsd/MonskyCheck147, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero147F   s₂(n) = 0 for every n in zeroList
    sel_pos147F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck147F
open MonskyCheck MonskyFast

def zeroList : List Nat := [29202, 29203, 29217, 29227, 29235, 29242, 29243, 29249, 29251, 29258, 29283, 29290, 29291, 29306, 29315, 29329, 29338, 29339, 29347, 29354, 29355, 29361, 29362, 29363, 29369, 29378, 29386, 29387, 29393]
def posList : List (Nat × Nat) := [(29201, 2), (29206, 3), (29207, 1), (29209, 2), (29210, 2), (29211, 2), (29213, 1), (29215, 1), (29218, 2), (29219, 2), (29221, 1), (29222, 3), (29226, 2), (29229, 1), (29230, 1), (29231, 1), (29233, 4), (29234, 2), (29238, 1), (29239, 1), (29245, 3), (29246, 1), (29247, 1), (29254, 1), (29255, 1), (29257, 4), (29261, 3), (29262, 1), (29263, 1), (29265, 2), (29266, 2), (29267, 2), (29269, 1), (29270, 1), (29271, 1), (29273, 4), (29274, 4), (29278, 1), (29279, 1), (29281, 2), (29285, 1), (29287, 1), (29289, 2), (29293, 1), (29294, 3), (29297, 2), (29298, 2), (29299, 2), (29301, 1), (29303, 1), (29305, 2), (29307, 2), (29309, 1), (29310, 1), (29311, 1), (29314, 2), (29317, 1), (29318, 3), (29319, 1), (29321, 2), (29323, 2), (29326, 1), (29327, 1), (29330, 2), (29333, 1), (29334, 1), (29335, 1), (29337, 2), (29341, 1), (29342, 3), (29343, 1), (29345, 2), (29346, 2), (29353, 2), (29357, 1), (29359, 1), (29365, 1), (29366, 1), (29370, 2), (29371, 2), (29373, 1), (29374, 1), (29377, 2), (29379, 2), (29381, 1), (29382, 1), (29383, 1), (29389, 1), (29390, 1), (29391, 3), (29395, 2), (29397, 1), (29398, 1), (29399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero147F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos147F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck147F

#print axioms MonskyCheck147F.sel_zero147F
#print axioms MonskyCheck147F.sel_pos147F
