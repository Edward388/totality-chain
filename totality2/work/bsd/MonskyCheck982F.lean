/-
  bsd/MonskyCheck982F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 196201 ≤ n ≤ 196400, the lists of
  bsd/MonskyCheck982, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero982F   s₂(n) = 0 for every n in zeroList
    sel_pos982F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck982F
open MonskyCheck MonskyFast

def zeroList : List Nat := [196202, 196219, 196233, 196242, 196243, 196257, 196266, 196274, 196282, 196283, 196289, 196291, 196298, 196306, 196307, 196314, 196331, 196339, 196345, 196355, 196361, 196363, 196369, 196370, 196377, 196379, 196385, 196386, 196387, 196395]
def posList : List (Nat × Nat) := [(196201, 2), (196203, 2), (196205, 3), (196206, 1), (196207, 1), (196210, 2), (196211, 2), (196213, 1), (196214, 1), (196215, 1), (196217, 2), (196221, 1), (196222, 1), (196223, 1), (196226, 2), (196229, 1), (196230, 1), (196234, 2), (196235, 2), (196237, 3), (196238, 1), (196239, 1), (196241, 2), (196246, 1), (196247, 1), (196251, 4), (196253, 1), (196255, 1), (196258, 2), (196261, 1), (196265, 2), (196267, 2), (196269, 1), (196270, 1), (196271, 1), (196273, 2), (196277, 1), (196278, 3), (196279, 1), (196285, 3), (196286, 1), (196287, 1), (196293, 1), (196295, 1), (196297, 4), (196301, 1), (196302, 1), (196303, 1), (196305, 2), (196309, 1), (196310, 1), (196311, 1), (196313, 2), (196315, 2), (196318, 3), (196319, 1), (196321, 4), (196322, 2), (196323, 2), (196327, 1), (196329, 2), (196330, 2), (196333, 1), (196334, 1), (196337, 2), (196338, 2), (196341, 1), (196342, 1), (196346, 2), (196347, 2), (196349, 3), (196351, 3), (196354, 2), (196357, 1), (196358, 1), (196359, 1), (196365, 1), (196366, 3), (196367, 3), (196373, 1), (196374, 1), (196381, 1), (196382, 1), (196390, 1), (196391, 1), (196393, 2), (196394, 2), (196397, 1), (196399, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero982F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos982F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck982F

#print axioms MonskyCheck982F.sel_zero982F
#print axioms MonskyCheck982F.sel_pos982F
