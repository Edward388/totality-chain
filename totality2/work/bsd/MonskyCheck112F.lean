/-
  bsd/MonskyCheck112F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 22201 ≤ n ≤ 22400, the lists of
  bsd/MonskyCheck112, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero112F   s₂(n) = 0 for every n in zeroList
    sel_pos112F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck112F
open MonskyCheck MonskyFast

def zeroList : List Nat := [22202, 22209, 22210, 22233, 22234, 22235, 22242, 22249, 22259, 22267, 22283, 22290, 22291, 22297, 22298, 22299, 22305, 22306, 22307, 22315, 22331, 22346, 22353, 22355, 22361, 22362, 22363, 22370, 22371, 22377, 22378, 22379, 22394, 22395]
def posList : List (Nat × Nat) := [(22205, 3), (22206, 1), (22207, 1), (22211, 2), (22213, 3), (22214, 1), (22215, 1), (22217, 2), (22219, 2), (22222, 3), (22223, 3), (22226, 2), (22227, 2), (22229, 1), (22231, 1), (22237, 3), (22238, 1), (22241, 2), (22243, 2), (22245, 1), (22247, 1), (22251, 2), (22254, 1), (22255, 1), (22258, 2), (22261, 1), (22262, 1), (22263, 1), (22265, 2), (22269, 1), (22270, 1), (22271, 1), (22273, 2), (22274, 2), (22277, 1), (22278, 1), (22279, 1), (22281, 2), (22282, 2), (22285, 1), (22286, 1), (22287, 1), (22289, 2), (22294, 1), (22301, 1), (22303, 1), (22309, 1), (22310, 1), (22313, 2), (22314, 2), (22317, 1), (22318, 1), (22319, 1), (22321, 4), (22322, 2), (22323, 2), (22327, 1), (22330, 2), (22333, 1), (22334, 1), (22335, 3), (22337, 2), (22339, 2), (22341, 1), (22342, 1), (22343, 1), (22345, 2), (22349, 1), (22351, 3), (22354, 2), (22357, 1), (22358, 1), (22359, 1), (22366, 1), (22367, 1), (22369, 2), (22373, 1), (22381, 1), (22386, 2), (22387, 2), (22389, 1), (22390, 1), (22391, 1), (22397, 1), (22398, 1), (22399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero112F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos112F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck112F

#print axioms MonskyCheck112F.sel_zero112F
#print axioms MonskyCheck112F.sel_pos112F
