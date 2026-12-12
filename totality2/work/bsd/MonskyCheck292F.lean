/-
  bsd/MonskyCheck292F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 58201 ≤ n ≤ 58400, the lists of
  bsd/MonskyCheck292, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero292F   s₂(n) = 0 for every n in zeroList
    sel_pos292F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck292F
open MonskyCheck MonskyFast

def zeroList : List Nat := [58202, 58209, 58210, 58211, 58218, 58227, 58241, 58243, 58259, 58267, 58273, 58281, 58283, 58298, 58299, 58315, 58330, 58345, 58346, 58354, 58362, 58363, 58370, 58371, 58379]
def posList : List (Nat × Nat) := [(58205, 1), (58206, 1), (58207, 1), (58213, 1), (58214, 1), (58215, 1), (58217, 2), (58219, 2), (58222, 1), (58223, 1), (58226, 2), (58229, 1), (58231, 1), (58233, 2), (58234, 2), (58235, 2), (58237, 1), (58238, 1), (58242, 2), (58245, 1), (58246, 1), (58247, 1), (58249, 2), (58251, 2), (58253, 3), (58254, 1), (58255, 1), (58258, 2), (58262, 1), (58263, 1), (58265, 2), (58269, 1), (58270, 1), (58271, 1), (58274, 2), (58277, 1), (58278, 1), (58279, 1), (58282, 2), (58285, 1), (58286, 3), (58287, 1), (58289, 2), (58290, 2), (58291, 2), (58294, 1), (58295, 3), (58297, 2), (58301, 3), (58303, 1), (58306, 2), (58307, 2), (58309, 1), (58313, 2), (58314, 2), (58317, 1), (58318, 1), (58319, 1), (58321, 2), (58323, 2), (58326, 3), (58327, 1), (58331, 2), (58333, 1), (58334, 1), (58335, 3), (58337, 2), (58339, 2), (58341, 1), (58342, 1), (58343, 1), (58349, 1), (58351, 1), (58353, 2), (58355, 2), (58358, 1), (58361, 4), (58366, 1), (58367, 1), (58369, 2), (58373, 1), (58377, 2), (58381, 1), (58382, 1), (58385, 2), (58386, 2), (58387, 2), (58389, 1), (58390, 1), (58391, 1), (58393, 2), (58394, 2), (58395, 2), (58397, 1), (58398, 1), (58399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero292F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos292F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck292F

#print axioms MonskyCheck292F.sel_zero292F
#print axioms MonskyCheck292F.sel_pos292F
